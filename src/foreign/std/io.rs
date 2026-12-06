use {
    crate::{Arbitrary, Result, Unstructured},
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
        T::size_hint(depth)
    }
}
