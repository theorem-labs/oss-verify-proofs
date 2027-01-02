(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU_KC : Z := AddrUS.f_keep_cap.
Definition SU_KC_RET1 : Z := (addr! (AddrUS.f_keep_cap + 0x40)).    
Definition SU_KC_RET2 : Z := (addr! (AddrUS.f_keep_cap + 0x5c)).    
Definition SU_KC_ZALLOC : Z := AddrUS.f_dsl_zalloc.
Definition SU_KC_MEMCPY : Z := AddrUS.f_memcpy.
Definition SU_KC_HPUT : Z := AddrUS.f_dsl_hput.
Definition SU_KC_SRC : Z := AddrUS.d_sc_file.    
 
Definition KC_CAPZ : Z := 16384.

 
Definition kc_n (n : Z) : Z := Z.min n KC_CAPZ.
Lemma kc_n_range : forall n, 0 < n -> 0 < kc_n n <= 16384.
Proof. intros n H. unfold kc_n, KC_CAPZ. lia. Qed.

Section KeepCapRawSU.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA kind n lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis HK : zu64 kind.
  Hypothesis Hn : zu64 n.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^64.

   
  Definition kc_frameSU (m : word -> option byte) (scr : list byte) : Prop :=
    rw_cells psegsUS m (sp + -48) [CB 8 scr; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

   
  Lemma kc_enterSU : forall (Q : machine_state -> Prop) (m : word -> option byte),
    stk psegsUS m lo sp -> mem_inv psegsUS m ->
    (n = 0 -> forall (m' : word -> option byte),
       munch [(sp - 48, sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 n) x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    (n <> 0 -> forall (m' : word -> option byte) (scr : list byte),
       munch [(sp - 48, sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (sp + -48) -> kc_frameSU m' scr ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 SU_KC_RET1) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 (kc_n n)) (Z_to_bv 64 kind)
                  (Z_to_bv 64 vA) (Z_to_bv 64 (kc_n n)) (Z_to_bv 64 n) x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 SU_KC_ZALLOC) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 n) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU_KC) fc None m (seg_rom psegsUS)).
  Proof using HvA HK Hn LO SPH.    
    intros Q m ST MI K0 K1. unfold zu64 in HvA, HK, Hn. unfold SU_KC, SU_KC_RET1, SU_KC_ZALLOC in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec n 0) as [En|Nn].
    -  
      br_t Br. clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. eapply (K0 En); [exact MU| exact WM| assumption| exact ST].
    - br_f Br. clear Br.
       
      zstep. zstep. zstep. zstep. zstep.
      destruct (Z_lt_dec n 16384) as [LT|GE].
      + br_t Br. clear Br. zstep. zstep. zstep.
        assert (E : kc_n n = n) by (unfold kc_n, KC_CAPZ; lia). rewrite E in K1.
        eapply (K1 Nn); [exact MU| exact WM| assumption| exact ST| exact FR].
      + br_f Br. clear Br. zstep. zstep. zstep. zstep.
        assert (E : kc_n n = 16384) by (unfold kc_n, KC_CAPZ; lia). rewrite E in K1.
        eapply (K1 Nn); [exact MU| exact WM| assumption| exact ST| exact FR].
  Qed.

   
  Lemma kc_nullSU : forall (Q : machine_state -> Prop) (m : word -> option byte) (scr : list byte)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (n' : Z),
    stk psegsUS m lo (sp + -48) -> kc_frameSU m scr -> mem_inv psegsUS m ->
    (forall (m' : word -> option byte), m' = m -> stk psegsUS m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
              F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 SU_KC_RET1) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 n') (Z_to_bv 64 kind)
               (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 SU_KC_RET1) fc None m (seg_rom psegsUS)).
  Proof using HvA HK Hn LO SPH.    
    intros Q m scr y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 n' ST FR MI K. unfold zu64 in HvA, HK, Hn.
    unfold SU_KC_RET1, kc_frameSU in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_t Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. eapply K; [reflexivity| exact ST].
  Qed.

   
  Lemma kc_copySU : forall (Q : machine_state -> Prop) (m : word -> option byte) (scr : list byte)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (q n' : Z) (src junk : list byte),
    stk psegsUS m lo (sp + -48) -> kc_frameSU m scr -> mem_inv psegsUS m ->
    0 < q -> q + n' <= 2^64 -> 0 < n' <= 16384 -> SU_KC_SRC + n' <= 2^64 ->
    bytes_at psegsUS m SU_KC_SRC src -> length src = Z.to_nat n' -> rw_cells psegsUS m q [CB (Z.to_nat n') junk] ->
    (SU_KC_SRC + n' <= q \/ q + n' <= SU_KC_SRC) ->
     
    (q + n' <= lo \/ sp <= q) ->
    (forall (m' : word -> option byte) (z5 z6 z7 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(q, q + n')] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' q [CB (Z.to_nat n') src] -> bytes_at psegsUS m' SU_KC_SRC src ->
       evt psegsUS Q
         (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 z5 z6 z7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 q) (Z_to_bv 64 n') z14 z15 z16 z17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
             F (Z_to_bv 64 SU_KC_HPUT) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 SU_KC_RET1) (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 n') (Z_to_bv 64 kind)
               (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (Z_to_bv 64 SU_KC_RET1) fc None m (seg_rom psegsUS)).
  Proof using HvA HK Hn LO SPH.    
    intros Q m scr y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 q n' src junk ST FR MI Hq QB NR PB SRC LEN DST SEP APART K.
    unfold zu64 in HvA, HK, Hn. unfold SU_KC_RET1, SU_KC_HPUT, SU_KC_SRC, kc_frameSU in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
     
    zstep. br_f Br. clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep.
     
    eapply evt_cut.
    { eapply (memcpy_spec (Z_to_bv 64 SU_KC_RET2) (Z_to_bv 64 (sp + -48)) x3 x4 _ _ _ (Z_to_bv 64 n') (Z_to_bv 64 kind) (Z_to_bv 64 q)
              (Z_to_bv 64 AddrUS.d_sc_file) (Z_to_bv 64 n') _ _ _ _ _ (Z_to_bv 64 vA) (Z_to_bv 64 q) x20 x21 x22 x23 x24 x25 x26 x27
              _ _ _ _ F fc m src junk);
        rewrite ?unsigned_lit by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
    cbv beta. intros ms' PO. unfold memcpy_post in PO.
    destruct PO as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI' & DST' & SRC').
    rewrite ?unsigned_lit in MU by lia. rewrite ?unsigned_lit in DST' by lia. rewrite ?unsigned_lit in SRC' by lia.
    assert (FR' : rw_cells psegsUS m' (sp + -48) [CB 8 scr; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
      by (eapply rw_cells_transport; [exact FR| exact MU| exact WM| cbn; lia]).
    assert (ST' : stk psegsUS m' lo (sp + -48)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
    clear FR ST SRC DST MI. rename FR' into FR. rename ST' into ST.
    unfold SU_KC_RET2. replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_keep_cap + 0x5c)))) with (Z_to_bv 64 (addr! (AddrUS.f_keep_cap + 0x5c)))
      by (apply bv_eq; vm_compute; reflexivity).
     
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    eapply K; [exact MU| exact WM| exact MI'| exact ST| exact DST'| exact SRC'].
  Qed.
End KeepCapRawSU.
