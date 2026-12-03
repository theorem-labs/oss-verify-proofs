(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template               (md5         ) with the patch list                         (2 patches). THE NON-WALK PART (split by name): the template before `Section FXG`: the one lemma ptw_iv, word for word (image-free). The code points and the five walks of in()'s NULL path are in                      *)
(* ZIB_A, A-CB (g-residue,           ): the ASan twin of              in() answers nothing at one of inflateBack's
   PULL points, so the walk goes to in()'s refusal stub (+0x2758: have = 0, next = NULL, s3 = s6 = Z_BUF_ERROR) and on
   to inf_leave. Every PULL is `mv a0,s9 (or s11); mv a1,s7; ld a2,432(s1); jalr a2; mv s5,a0; bnez a0,..; j +0x2758`,
   so each site gives its own return path to the stub (RF below, which may write s5). ib_in runs on the callees'
   stack (its ra slot at CSP - 8), and its checks read the ctx's and next's shadow. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a.   (* BOTH (b3 draft, the split): the Require of the walk text IbCb6a is dropped: this part takes no name from it; IbIn6aW.v Requires it *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** two ranges with no common point are apart, as an interval disjunction *)
Lemma ptw_iv : forall a n b m, 0 < n -> 0 < m ->
  (forall x, a <= x < a + n -> ~ (b <= x < b + m)) -> a + n <= b \/ b + m <= a.
Proof.
  intros a n b m Hn Hm H.
  destruct (Z_lt_le_dec b a) as [L|L].
  - pose proof (H a ltac:(lia)). lia.
  - destruct (Z_lt_le_dec b (a + n)) as [L2|L2]; [|lia].
    exfalso. apply (H b); lia.
Qed.

(* BOTH (b3 draft, the split): the code points and the walks of in()'s NULL path are in IbIn6aW.v *)
