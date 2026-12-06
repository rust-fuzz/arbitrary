use {
    crate::{Arbitrary, MaxRecursionReached, Result, Unstructured},
    std::io::Cursor,
};

impl<'a, T> Arbitrary<'a> for Cursor<T>
where
    T: Arbitrary<'a>,
{
    fn arbitrary(u: &mut Unstructured<'a>) -> Result<Self> {
        T::arbitrary(u).map(Cursor::new)
    }

    fn arbitrary_take_rest(u: Unstructured<'a>) -> Result<Self> {
        T::arbitrary_take_rest(u).map(Cursor::new)
    }

    #[inline]
    fn size_hint(depth: usize) -> (usize, Option<usize>) {
        Self::try_size_hint(depth).unwrap_or_default()
    }

    #[inline]
    fn try_size_hint(depth: usize) -> Result<(usize, Option<usize>), MaxRecursionReached> {
        T::try_size_hint(depth)
    }
}
