(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G6; offered to                for deflate_stored, same 352-byte frame): DeflKit6a.DI
   at a function's exit turned into the whole-call post, for any frame FR (U's D6U/Defl6u_E8M.DI_fin, generalised):
   - [DI_finA]: DI m1 m X, with the memory m1 it is relative to agreeing with the call's outside Fx (the frame, and the
     fake frame when a callee wrote it), gives ZR6a at X, agree_out over ZRFo .. ++ Fo (any Fo covering Fx outside
     ZRFo), rod6a, ROM, growth and lzk. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod BitsLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma in_franges_appA : forall (F G : franges) x, in_franges (F ++ G) x <-> in_franges F x \/ in_franges G x.
Proof.
  induction F as [|[lo n] F IH]; intros G x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Fin.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K FR : Z).
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation OLEN := (fun X : deflate_state => Z.of_nat (length (cs_out_rev (ds_strm X)))).

Lemma DI_finA : forall (Fx Fo : franges) m1 m X,
  0 <= FR -> DI m1 m X -> agree_out Fx mem m1 ->
  (forall x, in_franges Fx x -> in_franges (ZRFo K S sp p zp ds (OLEN X) ++ Fo) x) ->
  ZR6a m S p zp X /\ agree_out (ZRFo K S sp p zp ds (OLEN X) ++ Fo) mem m /\ rod6a m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof using .
  intros Fx Fo m1 m X HFR (HB & HR & HS3) Hag1 Hsub.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo K S sp p zp ds (OLEN X) ++ Fo) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1 | exact Hsub].
    - eapply agree_out_weaken; [exact HAG|]. intros x Hx. apply in_franges_appA. left.
      unfold DeflKit6a.GDo, ZRFo in *. cbn [in_franges] in Hx |- *. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6a, ds6a_windowA, ds6a_prevA, ds6a_headA, ds6a_pendA. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

End Fin.
End FXG.
