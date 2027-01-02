(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the lemmas iend_second and inflateEnd_ok, which no proof uses, are taken out,
   and so is what is left of the section IEND; the faster step tactics of Lib/WalkMem.v are loaded; comments that say
   nothing about the proof are taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Arr Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio Prog ZTarget Target ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Rnd Layout Drv_kit F_fwrite Z_kit Zlib_iface Zh_kit Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState RefInflateSafeD RefInflateSafeTY ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Definition PC_IE_RET1 : Z := 0x1eecc.
Definition PC_IE_RET2 : Z := 0x1eee4.

Definition ie_at_free (S lo ret ptr : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 (wz ptr) a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz Z_ZCFREE) fc None m' (seg_rom psegs)
    /\ rw_cells psegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
    /\ stk psegs m' lo (bv_unsigned sp + -16)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma iend_to_free : forall (L : ilay) (s : inflate_state) (msg adler : Z) (dt : word) (p3 : list byte) (resv : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> 0x5c000 <= lo ->
  rw_cells psegs m (il_S L + 48) (izs_priv_cells L msg adler dt p3 resv) -> isA m L s ->
  bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 -> 0 < il_As L -> il_As L + 7176 <= lo ->
  16180 <= is_mode s <= 16211 -> (is_window_blk s <> None -> 0 < il_Aw L < 2^63) ->
  mem_inv psegs m ->
  evt psegs (ie_at_free (il_S L) lo (if is_window_blk s then PC_IE_RET1 else PC_IE_RET2) (if is_window_blk s then il_Aw L else il_As L)
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (il_S L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_INFLATEEND) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZQ GA SPS S63 As0 As1 RM RW MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold izs_priv_cells, Z_ZCALLOC, Z_ZCFREE in ZQ. open_isA GA.
  unfold Z_INFLATEEND. carve_frame 16%nat STK.
  do 3 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 4 zs. rewrite (swrap32_sub _ 16180) by (try reflexivity; lia). do 2 zs. br_false.
  do 4 zs.
  destruct (is_window_blk s) as [wb|] eqn:EW; cbn [win_addr].
  - specialize (RW ltac:(discriminate)). zs. br_false. do 4 zs.
    apply evt_done. unfold ie_at_free. do 15 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
  - zs. br_true. do 3 zs.
    apply evt_done. unfold ie_at_free. do 15 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma iend_to_free2 : forall (L : ilay) (msg adler : Z) (dt : word) (p3 : list byte) (resv : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk psegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> 0x5c000 <= lo ->
  rw_cells psegs m (il_S L + 48) (izs_priv_cells L msg adler dt p3 resv) ->
  bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR (wz PC_IE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz (il_S L)) s1 a0 (wz (il_As L)) a2 a3 a4 a5 a6 a7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz Z_ZCFREE) fc None m (seg_rom psegs))
    (MS (mkR (wz PC_IE_RET1) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz (il_S L)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_IE_RET1) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZQ SPS S63 MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold izs_priv_cells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold PC_IE_RET1. do 6 zs.
  apply evt_done. do 14 eexists. reflexivity.
Qed.

Lemma iend_tail : forall (L : ilay) (msg adler : Z) (dt : word) (p3 : list byte) (resv : word) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (bv_unsigned sp + -16) [C8 s0; C8 ra] -> stk psegs m lo (bv_unsigned sp + -16) -> lo <= bv_unsigned sp - 32 -> 0x5c000 <= lo ->
  rw_cells psegs m (il_S L + 48) (izs_priv_cells L msg adler dt p3 resv) ->
  bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegs)
               /\ munch [(lo, bv_unsigned sp); (il_S L + 48, il_S L + 112)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
               /\ exists j, rw_cells psegs m' (il_S L + 48) [CB 64 j])
    (MS (mkR (wz PC_IE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz (il_S L)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_IE_RET2) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZQ SPS S63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (il_S L + 48, il_S L + 112)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold izs_priv_cells, Z_ZCALLOC, Z_ZCFREE in ZQ.
  unfold PC_IE_RET2. do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  destruct (rw_cells_forget psegs _ _ _ ZQ) as (j & Hj). exists j. exact Hj.
Qed.

Section ZFREE.
  Hypothesis FREE : rfree_stmt.

  Lemma izfree : forall {A : Type} (K : unit -> Monad.M PState A) (POST : A -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LBc : list block) (p : bptr) (Ab n lo B : Z) (errv : word),
    RHEAP s LBc m -> In (p, Ab, n) LBc ->
    rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RFREE_STACK ->
    rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m -> tp = Z_to_bv 64 RATP ->
    a1 = wz Ab ->
    (forall (s' : PState) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' (errno_addr tp) [C4 errv] -> rauxv_ok m' B ->
       rheap_pres (lb_remove p LBc) (bv_unsigned sp) m m' -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
       RHEAP s' (lb_remove p LBc) m' ->
       implM psegs (K tt) s' POST
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implM psegs (bind lops (lib_free lops (Some p)) K) s POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ZCFREE) fc None m (seg_rom psegs)).
  Proof.
    intros until errv. intros HP HIN AUX SPB STK CEIL LOSP ERRC MI TP -> KONT.
    cbn [bind lops Target.ops lib_free].
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold implM. iprefix. unfold Z_ZCFREE. zstep. zstep. apply evt_done.
    lazymatch goal with |- ITree.impl _ _ (?tm _) _ ?msx => change (implM psegs tm s POST msx) end.
    eapply implM_bind.
    { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s LBc p Ab n lo B errv);
        [ exact HP | exact HIN | exact AUX | exact SPB | exact STK | exact CEIL | exact LOSP | exact ERRC | exact MI | exact TP | reflexivity ]. }
    cbv beta. intros [] s' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR' & EFA' & ESO' & HP').
    exact (KONT s' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' MI' ST' ERR' AUX' HPR' EFA' ESO' HP').
  Qed.

  Lemma izfree_last : forall (POST : unit -> PState -> machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LBc : list block) (p : bptr) (Ab n lo B : Z) (errv : word),
    RHEAP s LBc m -> In (p, Ab, n) LBc ->
    rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegs m lo (bv_unsigned sp) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp - RFREE_STACK ->
    rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m -> tp = Z_to_bv 64 RATP ->
    a1 = wz Ab ->
    (forall (s' : PState) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> rw_cells psegs m' (errno_addr tp) [C4 errv] -> rauxv_ok m' B ->
       rheap_pres (lb_remove p LBc) (bv_unsigned sp) m m' -> ps_fa s' = ps_fa s -> ps_so s' = ps_so s ->
       RHEAP s' (lb_remove p LBc) m' ->
       evt psegs (POST tt s')
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    implM psegs (lib_free lops (Some p)) s POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_ZCFREE) fc None m (seg_rom psegs)).
  Proof.
    intros until errv. intros HP HIN AUX SPB STK CEIL LOSP ERRC MI TP -> KONT.
    cbn [lops Target.ops lib_free].
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
    unfold implM. iprefix. unfold Z_ZCFREE. zstep. zstep. apply evt_done.
    lazymatch goal with |- ITree.impl _ _ (?tm _) _ ?msx => change (implM psegs tm s POST msx) end.
    eapply implM_post_evt''.
    { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s LBc p Ab n lo B errv);
        [ exact HP | exact HIN | exact AUX | exact SPB | exact STK | exact CEIL | exact LOSP | exact ERRC | exact MI | exact TP | reflexivity ]. }
    intros [] s' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR' & EFA' & ESO' & HP').
    exact (KONT s' u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' MI' ST' ERR' AUX' HPR' EFA' ESO' HP').
  Qed.
End ZFREE.

Lemma iblocks_inv' : forall (w w' : option bptr) Aw Aw' (sp_ sp' : bptr) As As',
  Zlib_iface.iblocks w Aw sp_ As = iblk_list w' Aw' sp' As' -> w' = w /\ sp' = sp_ /\ As' = As /\ (w <> None -> Aw' = Aw).
Proof.
  intros w w' Aw Aw' sp_ sp' As As'. unfold Zlib_iface.iblocks, iblk_list, the_zapi. cbn [z_wsize z_isize zinst].
  destruct w as [wp|]; destruct w' as [wp'|]; cbn [app]; intros E; try discriminate E.
  - injection E as E1 E2 E3 E4. subst. repeat split; reflexivity.
  - injection E as E1 E2. subst. repeat split; try reflexivity. intros NE. exfalso. apply NE. reflexivity.
Qed.

End WithCeiling0.
