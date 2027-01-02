(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan back-mode inflate_fast,           ): back-mode copy sources (InfBack.cp1_bk: the window IS the output
   buffer). A copy source fr is the output byte out[fidx fr], at P0 + fidx fr, with J6S's src_ok at window length ON.
   No section variable beyond the memory's names, so every walk file calls these with the same arguments. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwCtxA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section BkSrc.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {segs : list Segment} {mem : word -> option byte} {sp : Z} {c : icall} {ZP S P0 : Z}.
Local Notation ON := (arr_len (ic_outbuf c)).

Lemma src_ok_fidx : forall bnd fr, src_ok ON bnd fr -> bnd <= ON -> 0 <= fidx fr < ON.
Proof. intros bnd fr H Hb. destruct fr as [i|i]; cbn [src_ok fidx] in H |- *; lia. Qed.
Lemma fval_byte_bk : forall SV m ob bnd fr, MEMINV segs mem sp ON ZP S P0 SV m ob -> src_ok ON bnd fr -> bnd <= ON ->
  0 <= arr_get ob (fidx fr) < 256.
Proof. intros SV m ob bnd fr HM H Hb. exact (MEMI_ob_b SV m ob HM _ (src_ok_fidx bnd fr H Hb)). Qed.
Lemma src_read_bk : forall SV m ob bnd fr a, MEMINV segs mem sp ON ZP S P0 SV m ob -> src_ok ON bnd fr -> bnd <= ON ->
  a = P0 + fidx fr ->
  exists bs, rdn segs m (zw a) 1 = Some bs /\ bytes_le_to_Z bs = arr_get ob (fidx fr).
Proof.
  intros SV m ob bnd fr a HM H Hb ->. pose proof (src_ok_fidx bnd fr H Hb) as Hi.
  exact (bytes_read segs m P0 ON (arr_get ob) (fidx fr) (MEMI_out SV m ob HM) Hi (MEMI_ob_b SV m ob HM _ Hi)).
Qed.
End BkSrc.
