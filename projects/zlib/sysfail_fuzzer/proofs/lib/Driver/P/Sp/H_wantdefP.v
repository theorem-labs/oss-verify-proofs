(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require want_def_tail_stmtOS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_WANT_DEF' : Z := AddrPS.f_want_def.                         
Definition P_WD_RET_HGET : Z := (addr! (AddrPS.f_want_def + 0x40)).      
Definition P_WD_STORE : Z := (addr! (AddrPS.f_want_def + 0x50)).         
Definition P_WD_RET_ZALLOC : Z := (addr! (AddrPS.f_want_def + 0x64)).    
Definition P_WD_CHOICES : Z := (addr! (AddrPS.f_want_def + 0xa4)).       
Definition P_WD_WB : Z := (addr! (AddrPS.f_want_def + 0x15c)).           
Definition P_WD_MLST : Z := (addr! (AddrPS.f_want_def + 0x19c)).         
Definition P_WD_EXIT : Z := (addr! (AddrPS.f_want_def + 0x26c)).         
Definition P_WD_RET_INIT' : Z := (addr! (AddrPS.f_want_def + 0x23c)).    
Definition P_DSL_HGET' : Z := AddrPS.f_dsl_hget.
Definition P_DSL_ZALLOC' : Z := AddrPS.f_dsl_zalloc.                     
Definition P_DEFLATEINIT2' : Z := AddrPS.f_deflateInit2_.
Definition P_FA_READY : Z := AddrPS.d_fa_ready.                          
Definition K_DEFZ : Z := 3.

Section WantDefP.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp vA hn lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis Hhn : zu64 hn.
  Hypothesis LO : lo + 96 <= sp.
  Hypothesis SPH : sp + 8 <= 2^64.

  #[local] Notation wd_frame := (want_def_tail_stmtOS.wd_frameS sp).

   
  Lemma wdp_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsS m lo sp -> mem_inv psegsS m ->
    (forall (m' : word -> option byte),
       munch [(sp - 80, sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (sp + -80) ->
       wd_frame m' (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
       evt psegsS Q
         (MS (mkR (Z_to_bv 64 P_WD_RET_HGET) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) x9
                  (Z_to_bv 64 vA) (Z_to_bv 64 K_DEFZ) (Z_to_bv 64 (sp + -80)) x13 x14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_DSL_HGET') fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 hn) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_WANT_DEF') fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros ST MI K. unfold zu64 in HvA, Hhn. unfold P_WANT_DEF', P_WD_RET_HGET, P_DSL_HGET', K_DEFZ, want_def_tail_stmtOS.wd_frameS in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 80, sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. carve_frame 80%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR].
  Qed.

   
  Lemma wdp_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s : Z)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y10 y18 y19 y20 y21 y22 y23 : word),
    stk psegsS m lo (sp + -80) -> mem_inv psegsS m -> wd_frame m w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    (stk psegsS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 y8 (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WD_EXIT) fc None m (seg_rom psegsS)).
  Proof.
    intros until y23. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold P_WD_EXIT, want_def_tail_stmtOS.wd_frameS in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 11 zstep. release_frame FR ST sp. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

   
  Lemma wdp_hit0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s : Z)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 y21 y22 y23 : word),
    hn = 0 -> 1 <= s < 2^64 ->
    stk psegsS m lo (sp + -80) -> mem_inv psegsS m -> wd_frame m w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    (stk psegsS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WD_RET_HGET) fc None m (seg_rom psegsS)).
  Proof.
    intros until y23. intros HN0 SR ST MI FR K. unfold zu64 in HvA, Hhn. unfold P_WD_RET_HGET in *. subst hn.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_f Br. try clear Br. zstep. zstep. br_t Br. try clear Br.
    eapply wdp_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.

   
  Lemma wdp_store_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (s v19 : Z) (junk : word)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y10 y20 y21 y22 y23 : word),
    1 <= hn -> hn mod 8 = 0 -> 0 <= v19 < 2^64 ->
    (hn + 8 <= sp - 80 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegsS m lo (sp + -80) -> mem_inv psegsS m -> wd_frame m w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    rw_cells psegsS m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo sp ->
       rw_cells psegsS m' hn [C8 (Z_to_bv 64 v19)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) (Z_to_bv 64 s) y10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 v19) y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WD_STORE) fc None m (seg_rom psegsS)).
  Proof.
    intros until y23. intros HN1 HN8 VR SEP1 SEP2 ST MI FR HC K. unfold zu64 in HvA, Hhn. unfold P_WD_STORE, want_def_tail_stmtOS.wd_frameS in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(hn, hn + 8)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsS mx hn _ |- _ => rename H into HC1 end | idtac "noHC"];
      first [lazymatch goal with H : rw_cells psegsS mx (sp + -80) _ |- _ => rename H into FR1 end | idtac "noFR"];
      first [lazymatch goal with H : stk psegsS mx lo _ |- _ => rename H into ST1 end | idtac "noST"];
      first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply wdp_ret; [exact ST1| exact MI1| exact FR1|]. intros ST2. eapply K; [exact MU1| exact WM1| exact MI1| exact ST2| exact HC1].
  Qed.

   
  Lemma wdp_hitN : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (s n : Z) (junk : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y19 y20 y21 y22 y23 : word),
    1 <= hn -> hn mod 8 = 0 -> 1 <= s < 2^64 -> 0 <= n < 2^64 ->
    (hn + 8 <= sp - 80 \/ sp <= hn) -> (hn + 8 <= lo \/ sp <= hn) ->
    stk psegsS m lo (sp + -80) -> mem_inv psegsS m -> wd_frame m (Z_to_bv 64 n) x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    rw_cells psegsS m hn [C8 junk] ->
    (forall m', munch [(hn, hn + 8)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo sp ->
       rw_cells psegsS m' hn [C8 (Z_to_bv 64 n)] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WD_RET_HGET) fc None m (seg_rom psegsS)).
  Proof.
    intros until y23. intros HN1 HN8 SR NR SEP1 SEP2 ST MI FR HC K. unfold zu64 in HvA, Hhn. unfold P_WD_RET_HGET in *.
    pose proof FR as FR0. unfold want_def_tail_stmtOS.wd_frameS in FR0.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_f Br. try clear Br. zstep. zstep. br_f Br. try clear Br. zstep.
    clear FR0.
    eapply wdp_store_ret; [exact HN1| exact HN8| exact NR| exact SEP1| exact SEP2| exact ST| exact MI| exact FR| exact HC| exact K].
  Qed.

   
  Lemma wdp_miss : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word)
      (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_WD_RET_ZALLOC) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_ZALLOC') fc None m (seg_rom psegsS)) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WD_RET_HGET) fc None m (seg_rom psegsS)).
  Proof.
    intros. unfold zu64 in HvA, Hhn. unfold P_WD_RET_HGET, P_WD_RET_ZALLOC, P_DSL_ZALLOC' in *.
    zstep. br_t Br. try clear Br. zstep. zstep. zstep. assumption.
  Qed.

   
  Lemma wdp_znull : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y8 y9 y19 y20 y21 y22 y23 : word),
    stk psegsS m lo (sp + -80) -> mem_inv psegsS m -> wd_frame m w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    (stk psegsS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 y8 y9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) y19 y20 y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WD_RET_ZALLOC) fc None m (seg_rom psegsS)).
  Proof.
    intros until y23. intros ST MI FR K. unfold zu64 in HvA, Hhn. unfold P_WD_RET_ZALLOC in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    zstep. br_t Br. try clear Br. zstep.
    eapply wdp_ret; [exact ST| exact MI| exact FR| exact K].
  Qed.

  

  Lemma wdp_fill : forall (Q : machine_state -> Prop) (m : word -> option byte) (y1 : word) (q : Z) (v : vmc)
      (w0 x1 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y9 y11 y12 y13 y14 : word),
    1 <= q -> q + 112 <= 2^64 -> q mod 8 = 0 ->
    (q + 112 <= lo \/ sp <= q) -> (q + 112 <= P_FA_READY \/ P_FA_READY + 1 <= q) -> (q + 112 <= vA \/ vA + VSIZE <= q) ->
    stk psegsS m lo (sp + -80) -> mem_inv psegsS m -> wd_frame m w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 ->
    VAT psegsS m vA v -> vmc_wf v ->
    rw_cells psegsS m q [CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))] ->
    rw_cells psegsS m P_FA_READY [CB 1 [Z_to_bv 8 1]] ->
    (forall (m' : word -> option byte) (z12 z13 z14 : word),
       munch [(q + 64, q + 88)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (sp + -80) ->
       wd_frame m' w0 x23 x22 x21 x20 x19 x18 x9 x8 x1 -> VAT psegsS m' vA v ->
       rw_cells psegsS m' q ZdStmtDP.fresh_zstream_cells ->
       evt psegsS Q
         (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) (Z_to_bv 64 q) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v)) z12 z13 z14 x15 x16 x17
                  (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WD_CHOICES) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 (Z_to_bv 64 hn) y9 (Z_to_bv 64 q) y11 y12 y13 y14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_WD_RET_ZALLOC) fc None m (seg_rom psegsS)).
  Proof.
    intros until y14. intros Q1 QB Q8 SEP1 SEP2 SEP3 ST MI FR V WF QC FAR K. unfold zu64 in HvA, Hhn.
    unfold P_WD_RET_ZALLOC, P_WD_CHOICES, P_FA_READY, ZdStmtDP.fresh_zstream_cells, ZdStmtDP.P_FA_ZALLOC_HOOK',
           ZdStmtDP.P_FA_ZFREE_HOOK', want_def_tail_stmtOS.wd_frameS, VSIZE in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. unfold zu64 in R1, R2.
    pose proof (munch_refl [(q + 64, q + 88)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
     
    assert (E112 : sum_nat [64; 8; 8; 8; 24]%nat = Z.to_nat 112) by (vm_compute; reflexivity).
    pose proof (rw_cells_split_CB psegsS m q [] (Z.to_nat 112) _ [] [64; 8; 8; 8; 24]%nat QC E112) as QC5. cbn [mk_CB_cells app] in QC5. clear QC.
    replace (firstn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112))) with (repeat (Z_to_bv 8 0) 64) in QC5 by (vm_compute; reflexivity).
    replace (firstn 24 (skipn 8 (skipn 8 (skipn 8 (skipn 64 (repeat (Z_to_bv 8 0) (Z.to_nat 112))))))) with (repeat (Z_to_bv 8 0) 24) in QC5 by (vm_compute; reflexivity).
    vat_open V.
     
    zstep. br_f Br. try clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsS mx (sp + -80) _ |- _ => rename H into FR1 end | idtac "noFR"];
      first [lazymatch goal with H : rw_cells psegsS mx q _ |- _ => rename H into QC1 end | idtac "noQC"];
      first [lazymatch goal with H : stk psegsS mx lo _ |- _ => rename H into ST1 end | idtac "noST"];
      first [lazymatch goal with H : mem_inv psegsS mx |- _ => rename H into MI1 end | idtac "noMI"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegsS m mx |- _ => rename H into WM1 end | idtac "noWM"]
    end.
    eapply K; [exact MU1| exact WM1| exact MI1| exact ST1| exact FR1| vat_close; eassumption| exact QC1].
  Qed.
End WantDefP.

 
 
 
 
Definition wbZ (base wrap : Z) : Z := if wrap =? 0 then base else if wrap =? 1 then - base else base + 16.

Section ChoicesP.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp vA lo q : Z) (v : vmc) (payload : list byte).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HvA : zu64 vA.
  Hypothesis Hq : zu64 q.
  Hypothesis LO : lo + 96 <= sp.
  Hypothesis SPH : sp + 8 <= 2^64.

   
  Definition wc_v1 : vmc := set_pc v (u8_pc v).
  Definition wc_v2 : vmc := set_pc wc_v1 (u8_pc wc_v1).
  Definition wc_v3 : vmc := set_pc wc_v2 (u8_pc wc_v2).
  Definition wc_v4 : vmc := set_pc wc_v3 (u8_pc wc_v3).
  Definition wc_v5 : vmc := set_pc wc_v4 (u8_pc wc_v4).
  Definition wc_b1 : Z := u8_val v payload.
  Definition wc_b2 : Z := u8_val wc_v1 payload.
  Definition wc_b3 : Z := u8_val wc_v2 payload.
  Definition wc_b4 : Z := u8_val wc_v3 payload.
  Definition wc_b5 : Z := u8_val wc_v4 payload.
  Definition wc_level : Z := wc_b1 mod 11 - 1.
  Definition wc_bs : Z := wc_b2 mod 8.
  Definition wc_wrap : Z := wc_b3 mod 3.
  Definition wc_base : Z := if ((wc_bs =? 0) && negb (wc_wrap =? 0))%bool then 9 else 8 + wc_bs.
  Definition wc_wb : Z := wbZ wc_base wc_wrap.
  Definition wc_ml : Z := 1 + wc_b4 mod 9.
  Definition wc_st : Z := wc_b5 mod 5.

  Lemma u8_lt : forall w, mv_pc w < mv_frame_end w -> u8_val w payload = zbyte_at payload (mv_pc w) /\ u8_pc w = mv_pc w + 1.
  Proof. intros w H. unfold u8_val, u8_pc. replace (mv_pc w <? mv_frame_end w) with true by (symmetry; apply Z.ltb_lt; exact H). auto. Qed.
  Lemma u8_ge : forall w, mv_frame_end w <= mv_pc w -> u8_val w payload = 0 /\ u8_pc w = mv_pc w.
  Proof. intros w H. unfold u8_val, u8_pc. replace (mv_pc w <? mv_frame_end w) with false by (symmetry; apply Z.ltb_ge; exact H). auto. Qed.

   
  Lemma wdp_chA : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegsS m vA v -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m ->
    (forall (m' : word -> option byte) (z13 z14 : word),
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       VAT psegsS m' vA wc_v3 -> u8ro psegsS m' (mv_prog v) payload ->
       evt psegsS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc wc_v3))
                  (Z_to_bv 64 wc_wrap) z13 z14 x15 x16 x17
                  (Z_to_bv 64 vA) (Z_to_bv 64 wc_level) (Z_to_bv 64 wc_bs) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_WD_WB) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc v))
               x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_WD_CHOICES) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros V PB MI K. unfold zu64 in HvA, Hq. unfold P_WD_CHOICES, P_WD_WB in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_frame_end v WF) as Rfe. pose proof (wf_prog v WF) as Rpg. pose proof (wf_prog_len v WF) as Rpl.
    unfold zu64 in Rpc, Rfe, Rpg, Rpl.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
     
    assert (FIN : forall (m4 : word -> option byte) (z12 z13 z14 : word) (pc3 elv ebs : Z),
              pc3 = mv_pc wc_v3 -> elv = wc_level -> ebs = wc_bs -> z12 = Z_to_bv 64 wc_wrap ->
              munch [(vA + 16, vA + 24)] m m4 -> wmono psegsS m m4 -> mem_inv psegsS m4 ->
              rw_cells psegsS m4 vA (vcells (set_pc v pc3)) -> u8ro psegsS m4 (mv_prog v) payload ->
              evt psegsS Q
                (MS (mkR x1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 pc3)
                         z12 z13 z14 x15 x16 x17
                         (Z_to_bv 64 vA) (Z_to_bv 64 elv) (Z_to_bv 64 ebs) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrPS.f_want_def + 0x15c))) fc None m4 (seg_rom psegsS))).
    { intros m4 z12 z13 z14 pc3 elv ebs -> -> -> -> MU4 WM4 MI4 V4 PB4. eapply K; [exact MU4| exact WM4| exact MI4| | exact PB4].
      unfold VAT. replace wc_v3 with (set_pc v (mv_pc wc_v3)); [exact V4|].
      unfold wc_v3, wc_v2, wc_v1. destruct v; reflexivity. }
     
    assert (E1 : mv_pc wc_v1 = u8_pc v /\ mv_frame_end wc_v1 = mv_frame_end v) by (unfold wc_v1; destruct v; split; reflexivity).
    assert (E2 : mv_pc wc_v2 = u8_pc wc_v1 /\ mv_frame_end wc_v2 = mv_frame_end v) by (unfold wc_v2, wc_v1; destruct v; split; reflexivity).
    assert (E3 : mv_pc wc_v3 = u8_pc wc_v2) by (unfold wc_v3, wc_v2, wc_v1; destruct v; reflexivity).
    vat_open V.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT0|GE0].
    -  
      pose proof (u8_lt v LT0) as [U1v U1p].
      zstep. br_f Br. try clear Br.
      zstep. zstep. zstep. zstep.
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v) b1 (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RD1.
      zstep. pose proof (bv_unsigned_in_range 8 b1) as RB1. unfold bv_modulus in RB1. cbn in RB1.
      do 12 zstep.
      match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
        let Fb := (eval pattern (bv_unsigned b1) in (Z.land e 255)) in
        lazymatch Fb with ?f _ =>
          pose proof (byte_cases (fun r => Z.eqb (f r) (r mod 11)) ltac:(vm_compute; reflexivity) (bv_unsigned b1) RB1) as E11;
          cbv beta in E11; apply Z.eqb_eq in E11; rewrite E11
        end
      end.
      assert (LV : bv_unsigned b1 mod 11 + -1 = wc_level) by (unfold wc_level, wc_b1; rewrite U1v, ZB1; lia).
      pose proof (Z.mod_pos_bound (bv_unsigned b1) 11 ltac:(lia)) as M11.
      zstep.
       
      zstep.
      destruct (Z.ltb_spec (mv_pc v + 1) (mv_frame_end v)) as [LT1|GE1].
      +  
        assert (LT1' : mv_pc wc_v1 < mv_frame_end wc_v1) by (destruct E1 as [-> ->]; rewrite U1p; exact LT1).
        pose proof (u8_lt wc_v1 LT1') as [U2v U2p].
        br_t Br. try clear Br.
        zstep. zstep. zstep. zstep.
        destruct (nth_error_in payload (mv_pc v + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2).
        pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 1) b2 (wa (mv_prog v + (mv_pc v + 1))) PB NB2 ltac:(lia) eq_refl) as RD2.
        zstep. pose proof (bv_unsigned_in_range 8 b2) as RB2. unfold bv_modulus in RB2. cbn in RB2.
        zstep.
        assert (BS : Z.land (bv_unsigned b2) 7 = wc_bs).
        { unfold wc_bs, wc_b2. rewrite U2v. destruct E1 as [-> _]. rewrite U1p, ZB2. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. }
         
        zstep.
        destruct (Z.ltb_spec (mv_pc v + 1 + 1) (mv_frame_end v)) as [LT2|GE2].
        *  
          assert (LT2' : mv_pc wc_v2 < mv_frame_end wc_v2) by (destruct E2 as [-> ->]; rewrite U2p; destruct E1 as [-> _]; rewrite U1p; exact LT2).
          pose proof (u8_lt wc_v2 LT2') as [U3v U3p].
          br_f Br. try clear Br.
          zstep. zstep. zstep. zstep.
          destruct (nth_error_in payload (mv_pc v + 1 + 1) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3).
          pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc v + 1 + 1) b3 (wa (mv_prog v + (mv_pc v + 1 + 1))) PB NB3 ltac:(lia) eq_refl) as RD3.
          zstep. pose proof (bv_unsigned_in_range 8 b3) as RB3. unfold bv_modulus in RB3. cbn in RB3.
          do 8 zstep.
          match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
            let Fb := (eval pattern (bv_unsigned b3) in (Z.land e 255)) in
            lazymatch Fb with ?f _ =>
              pose proof (byte_cases (fun r => Z.eqb (f r) (r mod 3)) ltac:(vm_compute; reflexivity) (bv_unsigned b3) RB3) as E3m;
              cbv beta in E3m; apply Z.eqb_eq in E3m; rewrite E3m
            end
          end.
          eapply FIN; [ | exact LV| exact BS| | eassumption| eassumption| eassumption| vat_close; eassumption| eassumption].
          -- rewrite E3, U3p. destruct E2 as [-> _]. rewrite U2p. destruct E1 as [-> _]. rewrite U1p. lia.
          -- unfold wc_wrap, wc_b3. rewrite U3v. destruct E2 as [-> _]. rewrite U2p. destruct E1 as [-> _]. rewrite U1p, ZB3. reflexivity.
        *  
          assert (GE2' : mv_frame_end wc_v2 <= mv_pc wc_v2) by (destruct E2 as [-> ->]; rewrite U2p; destruct E1 as [-> _]; rewrite U1p; exact GE2).
          pose proof (u8_ge wc_v2 GE2') as [U3v U3p].
          br_t Br. try clear Br.
          zstep. zstep.
          eapply FIN; [ | exact LV| exact BS| | eassumption| eassumption| eassumption| vat_close; eassumption| eassumption].
          -- rewrite E3, U3p. destruct E2 as [-> _]. rewrite U2p. destruct E1 as [-> _]. rewrite U1p. lia.
          -- unfold wc_wrap, wc_b3. rewrite U3v. reflexivity.
      +  
        assert (GE1' : mv_frame_end wc_v1 <= mv_pc wc_v1) by (destruct E1 as [-> ->]; rewrite U1p; exact GE1).
        pose proof (u8_ge wc_v1 GE1') as [U2v U2p].
        assert (GE2' : mv_frame_end wc_v2 <= mv_pc wc_v2) by (destruct E2 as [-> ->]; rewrite U2p; destruct E1 as [-> _]; rewrite U1p; exact GE1).
        pose proof (u8_ge wc_v2 GE2') as [U3v U3p].
        br_f Br. try clear Br.
        zstep. zstep. br_f Br. try clear Br. zstep. zstep.
        eapply FIN; [ | exact LV| | | eassumption| eassumption| eassumption| vat_close; eassumption| eassumption].
        * rewrite E3, U3p. destruct E2 as [-> _]. rewrite U2p. destruct E1 as [-> _]. rewrite U1p. lia.
        * unfold wc_bs, wc_b2. rewrite U2v. reflexivity.
        * unfold wc_wrap, wc_b3. rewrite U3v. reflexivity.
    -  
      pose proof (u8_ge v GE0) as [U1v U1p].
      assert (GE1' : mv_frame_end wc_v1 <= mv_pc wc_v1) by (destruct E1 as [-> ->]; rewrite U1p; exact GE0).
      pose proof (u8_ge wc_v1 GE1') as [U2v U2p].
      assert (GE2' : mv_frame_end wc_v2 <= mv_pc wc_v2) by (destruct E2 as [-> ->]; rewrite U2p; destruct E1 as [-> _]; rewrite U1p; exact GE0).
      pose proof (u8_ge wc_v2 GE2') as [U3v U3p].
      zstep. br_t Br. try clear Br.
      zstep. zstep. br_t Br. try clear Br.
      zstep. zstep. br_f Br. try clear Br. zstep. zstep.
      eapply FIN; [ | | | | eassumption| eassumption| eassumption| vat_close; eassumption| eassumption].
      + rewrite E3, U3p. destruct E2 as [-> _]. rewrite U2p. destruct E1 as [-> _]. rewrite U1p. lia.
      + unfold wc_level, wc_b1. rewrite U1v. reflexivity.
      + unfold wc_bs, wc_b2. rewrite U2v. reflexivity.
      + unfold wc_wrap, wc_b3. rewrite U3v. reflexivity.
  Qed.

   
  Lemma wdp_wb : forall (Q : machine_state -> Prop) (m : word -> option byte) (bs wrap : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= bs < 8 -> 0 <= wrap < 3 ->
    (forall (z13 z14 : word) (ewb : Z), ewb = wbZ (if ((bs =? 0) && negb (wrap =? 0))%bool then 9 else 8 + bs) wrap ->
       evt psegsS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 wrap) z13 z14 x15 x16 x17
                  x18 x19 (Z_to_bv 64 ewb) (Z_to_bv 64 1)
                  x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_WD_MLST) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 wrap) x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 bs) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_WD_WB) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros BSR WRR K. unfold P_WD_WB, P_WD_MLST in *. unfold wbZ in K.
    assert (WC : wrap = 0 \/ wrap = 1 \/ wrap = 2) by lia.
     
    Local Ltac brc K := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
                          destruct c eqn:K; vm_compute in K; try discriminate K; clear K end.
    destruct (Z.eq_dec bs 0) as [B0|Bn0].
    - subst bs. cbn [Z.eqb andb negb] in K.
      destruct WC as [-> | [-> | ->]]; cbn [Z.eqb andb negb Pos.eqb] in K.
      +   zstep. zstep. zstep. zstep. zstep. brc Br. zstep. zstep. zstep. zstep. brc Br.
        zstep. zstep. brc Br. zstep. eapply K; lia.
      +   zstep. zstep. zstep. zstep. zstep. brc Br. zstep. zstep. zstep. brc Br.
        zstep. zstep. brc Br. zstep. eapply K; lia.
      +   zstep. zstep. zstep. zstep. zstep. brc Br. zstep. zstep. zstep. brc Br.
        zstep. zstep. brc Br. zstep. eapply K; lia.
    - replace (bs =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact Bn0). cbn [andb negb] in K.
      destruct WC as [-> | [-> | ->]]; cbn [Z.eqb andb negb Pos.eqb] in K.
      + zstep. zstep. zstep. zstep. zstep. rewrite (proj2 (Z.ltb_ge bs 1) ltac:(lia)). brc Br. zstep. zstep. zstep. zstep. brc Br.
        zstep. zstep. brc Br. zstep. eapply K; lia.
      + zstep. zstep. zstep. zstep. zstep. rewrite (proj2 (Z.ltb_ge bs 1) ltac:(lia)). brc Br. zstep. zstep. zstep. zstep. brc Br.
        zstep. zstep. brc Br. zstep. eapply K; lia.
      + zstep. zstep. zstep. zstep. zstep. rewrite (proj2 (Z.ltb_ge bs 1) ltac:(lia)). brc Br. zstep. zstep. zstep. zstep. brc Br.
        zstep. zstep. brc Br. zstep. eapply K; lia.
  Qed.

   
  Lemma wdp_chB : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb level : Z)
      (x1 x3 x4 x5 x6 x7 x8 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    u8_pre vA wc_v3 payload ->
    VAT psegsS m vA wc_v3 -> u8ro psegsS m (mv_prog v) payload -> mem_inv psegsS m ->
    (forall (m' : word -> option byte),
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       VAT psegsS m' vA wc_v5 -> u8ro psegsS m' (mv_prog v) payload ->
       evt psegsS Q
         (MS (mkR (Z_to_bv 64 P_WD_RET_INIT') (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q)
                  (Z_to_bv 64 q) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 wc_ml) (Z_to_bv 64 wc_st)
                  (Z_to_bv 64 want_def_tail_stmtOS.S_ZLIB_VERSION) (Z_to_bv 64 112)
                  (Z_to_bv 64 vA) (Z_to_bv 64 level) (Z_to_bv 64 wb) (Z_to_bv 64 wc_ml) (Z_to_bv 64 wc_st) x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_DEFLATEINIT2') fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 (mv_pc wc_v3))
               x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 vA) (Z_to_bv 64 level) (Z_to_bv 64 wb) (Z_to_bv 64 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_WD_MLST) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros PRE3 V PB MI K. unfold zu64 in HvA, Hq.
    unfold P_WD_MLST, P_WD_RET_INIT', P_DEFLATEINIT2', want_def_tail_stmtOS.S_ZLIB_VERSION in *.
    pose proof PRE3 as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc wc_v3 WF) as Rpc. pose proof (wf_frame_end wc_v3 WF) as Rfe. pose proof (wf_prog wc_v3 WF) as Rpg.
    unfold zu64 in Rpc, Rfe, Rpg.
    assert (EP3 : mv_prog wc_v3 = mv_prog v /\ mv_prog_len wc_v3 = mv_prog_len v /\ mv_frame_end wc_v3 = mv_frame_end v)
      by (unfold wc_v3, wc_v2, wc_v1; destruct v; repeat split; reflexivity).
    destruct EP3 as (EPg & EPl & EFe). rewrite EPg, EPl, EFe in *.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (E4 : mv_pc wc_v4 = u8_pc wc_v3 /\ mv_frame_end wc_v4 = mv_frame_end v) by (unfold wc_v4, wc_v3, wc_v2, wc_v1; destruct v; split; reflexivity).
    assert (E5 : mv_pc wc_v5 = u8_pc wc_v4) by (unfold wc_v5, wc_v4, wc_v3, wc_v2, wc_v1; destruct v; reflexivity).
    assert (FIN : forall (m4 : word -> option byte) (pc5 eml est : Z),
              eml = wc_ml -> est = wc_st ->
              munch [(vA + 16, vA + 24)] m m4 -> wmono psegsS m m4 -> mem_inv psegsS m4 ->
              rw_cells psegsS m4 vA (vcells (set_pc v pc5)) -> u8ro psegsS m4 (mv_prog v) payload -> pc5 = mv_pc wc_v5 ->
              evt psegsS Q
                (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_want_def + 0x23c))) (Z_to_bv 64 (sp + -80)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 q)
                         (Z_to_bv 64 q) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 eml) (Z_to_bv 64 est)
                         (Z_to_bv 64 AddrPS.a_compress2_z_1) (Z_to_bv 64 112)
                         (Z_to_bv 64 vA) (Z_to_bv 64 level) (Z_to_bv 64 wb) (Z_to_bv 64 eml) (Z_to_bv 64 est) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 AddrPS.f_deflateInit2_) fc None m4 (seg_rom psegsS))).
    { intros m4 pc5 eml est -> -> MU4 WM4 MI4 V4 PB4 ->. eapply K; [exact MU4| exact WM4| exact MI4| | exact PB4].
      unfold VAT. replace wc_v5 with (set_pc v (mv_pc wc_v5)); [exact V4|].
      unfold wc_v5, wc_v4, wc_v3, wc_v2, wc_v1. destruct v; reflexivity. }
    vat_open V.
     
    zstep.
    destruct (Z.ltb_spec (mv_pc wc_v3) (mv_frame_end v)) as [LT3|GE3].
    -  
      assert (LT3' : mv_pc wc_v3 < mv_frame_end wc_v3) by (replace (mv_frame_end wc_v3) with (mv_frame_end v) by (unfold wc_v3, wc_v2, wc_v1; destruct v; reflexivity); exact LT3).
      pose proof (u8_lt wc_v3 LT3') as [U4v U4p].
      br_t Br. try clear Br.
      zstep. zstep. zstep. zstep.
      destruct (nth_error_in payload (mv_pc wc_v3) ltac:(lia) ltac:(lia)) as (b4 & NB4 & ZB4).
      pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc wc_v3) b4 (wa (mv_prog v + mv_pc wc_v3)) PB NB4 ltac:(lia) eq_refl) as RD4.
      zstep. pose proof (bv_unsigned_in_range 8 b4) as RB4. unfold bv_modulus in RB4. cbn in RB4.
      do 8 zstep.
      match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
        let Fb := (eval pattern (bv_unsigned b4) in (Z.land e 255)) in
        lazymatch Fb with ?f _ =>
          pose proof (byte_cases (fun r => Z.eqb (f r) (1 + r mod 9)) ltac:(vm_compute; reflexivity) (bv_unsigned b4) RB4) as E9;
          cbv beta in E9; apply Z.eqb_eq in E9; rewrite E9
        end
      end.
      assert (ML : 1 + bv_unsigned b4 mod 9 = wc_ml) by (unfold wc_ml, wc_b4; rewrite U4v, ZB4; reflexivity).
       
      zstep.
      destruct (Z.ltb_spec (mv_pc wc_v3 + 1) (mv_frame_end v)) as [LT4|GE4].
      +  
        assert (LT4' : mv_pc wc_v4 < mv_frame_end wc_v4) by (destruct E4 as [-> ->]; rewrite U4p; exact LT4).
        pose proof (u8_lt wc_v4 LT4') as [U5v U5p].
        br_t Br. try clear Br.
        zstep. zstep. zstep. zstep.
        destruct (nth_error_in payload (mv_pc wc_v3 + 1) ltac:(lia) ltac:(lia)) as (b5 & NB5 & ZB5).
        pose proof (u8ro_read psegsS _ (mv_prog v) payload (mv_pc wc_v3 + 1) b5 (wa (mv_prog v + (mv_pc wc_v3 + 1))) PB NB5 ltac:(lia) eq_refl) as RD5.
        zstep. pose proof (bv_unsigned_in_range 8 b5) as RB5. unfold bv_modulus in RB5. cbn in RB5.
        do 7 zstep.
        match goal with |- context [Z_to_bv 64 (Z.land ?e 255)] =>
          let Fb := (eval pattern (bv_unsigned b5) in (Z.land e 255)) in
          lazymatch Fb with ?f _ =>
            pose proof (byte_cases (fun r => Z.eqb (f r) (r mod 5)) ltac:(vm_compute; reflexivity) (bv_unsigned b5) RB5) as E5m;
            cbv beta in E5m; apply Z.eqb_eq in E5m; rewrite E5m
          end
        end.
        zstep.
        do 10 zstep.
        eapply FIN; [exact ML| | eassumption| eassumption| eassumption| vat_close; eassumption| eassumption| ].
        * unfold wc_st, wc_b5. rewrite U5v. destruct E4 as [-> _]. rewrite U4p, ZB5. reflexivity.
        * rewrite E5, U5p. destruct E4 as [-> _]. rewrite U4p. lia.
      +  
        assert (GE4' : mv_frame_end wc_v4 <= mv_pc wc_v4) by (destruct E4 as [-> ->]; rewrite U4p; exact GE4).
        pose proof (u8_ge wc_v4 GE4') as [U5v U5p].
        br_f Br. try clear Br.
        zstep.
        do 10 zstep.
        eapply FIN; [exact ML| | eassumption| eassumption| eassumption| vat_close; eassumption| eassumption| ].
        * unfold wc_st, wc_b5. rewrite U5v. reflexivity.
        * rewrite E5, U5p. destruct E4 as [-> _]. rewrite U4p. lia.
    -  
      assert (GE3' : mv_frame_end wc_v3 <= mv_pc wc_v3) by (replace (mv_frame_end wc_v3) with (mv_frame_end v) by (unfold wc_v3, wc_v2, wc_v1; destruct v; reflexivity); exact GE3).
      pose proof (u8_ge wc_v3 GE3') as [U4v U4p].
      assert (GE4' : mv_frame_end wc_v4 <= mv_pc wc_v4) by (destruct E4 as [-> ->]; rewrite U4p; exact GE3).
      pose proof (u8_ge wc_v4 GE4') as [U5v U5p].
      br_f Br. try clear Br.
      zstep. br_t Br. try clear Br.
      zstep.
      do 10 zstep.
      eapply FIN; [ | | eassumption| eassumption| eassumption| vat_close; eassumption| eassumption| ].
      + unfold wc_ml, wc_b4. rewrite U4v. reflexivity.
      + unfold wc_st, wc_b5. rewrite U5v. reflexivity.
      + rewrite E5, U5p. destruct E4 as [-> _]. rewrite U4p. lia.
  Qed.
End ChoicesP.
