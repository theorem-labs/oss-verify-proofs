(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib P_fr_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S10_SRE.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
 
Lemma stdout_belowRE : RSTDOUT + 232 <= AddrUS.img_hi /\ RSTDOUT_BUF + 1024 <= AddrUS.img_hi /\ 0 <= RSTDOUT /\ 0 <= RSTDOUT_BUF.
Proof. cbn. lia. Qed.

Section FrLibRE.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Lemma statics0SU_frame_note : forall m m' W lo hi,
    statics0SU m -> munch W m m' -> wmono psegsUS m m' -> wnote W lo hi -> AddrUS.img_hi <= lo -> statics0SU m'.
  Proof.
    intros m m' W lo hi (armed & far & pad1 & pad2 & R1 & R2 & L1 & L2 & STC) MU WM WN GT. exists armed, far, pad1, pad2.
    repeat (split; [assumption|]). unfold PDSL_STATICS in *.
    eapply rw_cells_transport; [exact STC| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]].
  Qed.

  

  Lemma BasePSU_frame_note : forall F (d : DS) st st' m m' W,
    suactx_ok F -> BasePSU F d st m -> RHEAP st (ac_lb F) m ->
    munch W m m' -> wmono psegsUS m m' -> wnote W (ac_lo F) (ac_sp F + SU_TR_FRAME) ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
    BasePSU F d st' m'.
  Proof.
    intros F d st st' m m' W AOK (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & CB & MEMI & ST & AUX)
      HP MU WM WN MI' ST' SO' CB'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof stdout_belowRE as SB0.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    assert (GT : AddrUS.img_hi <= ac_lo F) by (cbn in *; lia).
    split; [eapply aef_cells_frame_note; [exact AEF| exact MU| exact WM| exact WN| exact GT]|].
    split; [exact SO'|].
    split. { eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame_note st (ac_lb F) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame_note; [exact UP| exact MU| exact WM| exact WN| exact GT]|].
    split; [eapply prelro_cells0_frame_note; [exact UR| exact MU| exact WN| exact GT]|].
    split; [eapply sys_cells_frame_note; [exact SYS| exact MU| exact WM| exact WN| exact GT]|].
    split; [eapply sbufs_cellsSU_frame_note; [exact SB| exact MU| exact WM| exact WN| exact GT]|].
    split; [exact CB'|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    clear -WN AAB ALO AL SB0 GT. induction W as [|[l h] W IH]; [constructor|]. inversion WN as [|iv W' F1 F2]; subst. cbn in F1.
    constructor; [cbn; unfold RAUXV_CELL; cbn in *; lia| apply IH; exact F2].
  Qed.
End FrLibRE.

 
 
 
Definition flag_orRE (f x : Z) : Z := if f =? 0 then x else 1.

Local Ltac unbandRE H := unfold SUCONSTS, const_cellsSU, SU_BAND_OFF in H; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed] in H.
Local Ltac rebandRE := unfold SUCONSTS, const_cellsSU, SU_BAND_OFF; cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed].



Lemma tr_RESU : forall (Q : machine_state -> Prop) (SPF af rep : Z) (k : suconst) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> 0 <= rep <= 3 -> 0 <= pk_c0 k < 256 ->
  VAT psegsUS m (SPF + SU_V_OFF) v -> zi31 (mv_failed v) -> SUCONSTS m SPF k af -> mem_inv psegsUS m ->
  (forall m' : word -> option byte, rep <> Z.land (pk_c0 k) 3 ->
     SUCONSTS m' SPF k (flag_orRE (mv_failed v) af) -> munch [(SPF + 72, SPF + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 (Z.land (pk_c0 k) 3))
                          x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_REPEAT_HEAD) fc None m' (seg_rom psegsUS))) ->
  (forall m' : word -> option byte, rep = Z.land (pk_c0 k) 3 ->
     SUCONSTS m' SPF k (flag_orRE (mv_failed v) af) -> munch [(SPF + 72, SPF + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (rep + 1)) (Z_to_bv 64 (Z.land (pk_c0 k) 3))
                          x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_X) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_RE) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB RR C0 V WF BD MI K1 K2.
  unfold slregsSU, SU_RE, SU_X, SU_REPEAT_HEAD, SU_TR_FRAME, SU_V_OFF, SU_VH_OFF, SU_VH_END in *.
  pose proof (munch_refl [(SPF + 72, SPF + 80)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  unfold zi31 in WF.
  assert (C3 : 0 <= Z.land (pk_c0 k) 3 <= 3) by (pose proof (cfg_repeats_range (pk_c0 k) C0); unfold cfg_repeats in *; lia).
  vat_open V. unbandRE BD.
   
  zstep. rewrite (sx32_small (mv_failed v)) by lia. zstep.
   
  assert (TAIL : forall (mq : word -> option byte) (y10 : word),
    rw_cells psegsUS mq (SPF + 64) (const_cellsSU SPF k (flag_orRE (mv_failed v) af)) ->
    munch [(SPF + 72, SPF + 80)] m mq -> wmono psegsUS m mq -> mem_inv psegsUS mq ->
    evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 1008)) (Z_to_bv 64 (SPF + 624)) y10 x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 SU_FNV_BASIS) (Z_to_bv 64 255) x20 (Z_to_bv 64 16) (Z_to_bv 64 SU_FNV_PRIME) (Z_to_bv 64 1)
                        (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 rep) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0xb6c))) fc None mq (seg_rom psegsUS))).
  { intros mq y10 BDq MUq WMq MIq. clear BD MU WM MI V. unbandRE BDq.
    zstep. match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
    zstep. zstep.
    destruct (Z.eq_dec rep (Z.land (pk_c0 k) 3)) as [ER|NR].
    - br_f Br. clear Br. eapply (K2 _ ER); [rebandRE; exact BDq| exact MUq| exact WMq| exact MIq].
    - br_t Br. clear Br. eapply (K1 _ NR); [rebandRE; exact BDq| exact MUq| exact WMq| exact MIq]. }
  destruct (Z.eq_dec (mv_failed v) 0) as [F0|F1].
  - br_t Br. clear Br. apply (TAIL _ _); [| exact MU| exact WM| exact MI].
    unfold flag_orRE. rewrite (proj2 (Z.eqb_eq _ _) F0). rebandRE. exact BD.
  - br_f Br. clear Br. zstep. zstep. apply (TAIL _ _); [| exact MU| exact WM| exact MI].
    unfold flag_orRE. rewrite (proj2 (Z.eqb_neq _ _) F1). rebandRE. exact BD.
Qed.

Section FragsSUproof.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
   
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
   

  Theorem frag_RE_proofSU : frag_RE_stmtSU hp.
  Proof using hp.
    unfold frag_RE_stmtSU. intros F K d st m s sv rep any_failed x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 FR fc
      SP SU SPR SL FL DC RR.
    destruct SU as ((c & V & REL & WF & ARR & HP & S0 & BASE) & DA & DL).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof stdout_belowRE as SB.
     
    assert (GT : AddrUS.img_hi <= ac_lo F) by (clear -AL CE; cbn in *; lia).
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in ALO, AAB |- *.
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
     
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EF & _).
    assert (FW : zi31 (mv_failed c)) by (rewrite EF; unfold zi31, zb; destruct (d_failed d); lia).
    assert (RK : k_repeats K = Z.land (pk_c0 (ac_k F)) 3 + 1) by (rewrite <- N6; reflexivity).
    assert (CB : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      by (destruct BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CB & _); exact CB).
     
    assert (POST : forall (m' : mem),
      SUCONSTS m' (ac_sp F) (ac_k F) (flag_orRE (mv_failed c) (ps_af s)) ->
      munch [(ac_sp F + 72, ac_sp F + 80)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
      RepHeadPSU F d st m' /\ sprivSU F (PSLSU (flag_orRE (mv_failed c) (ps_af s))) sv m'
      /\ slots_invSU F K (PSLSU (flag_orRE (mv_failed c) (ps_af s)))
      /\ flags_slotsSU (PSLSU (flag_orRE (mv_failed c) (ps_af s))) (any_failed || d_failed d) /\ presSU F (winSpSU F) m m').
    { intros m' BD' MU WM MI'.
      assert (WN : wnote [(ac_sp F + 72, ac_sp F + 80)] (ac_lo F) (ac_sp F + 1184)) by (unfold wnote; repeat constructor; cbn; lia).
      assert (TR : forall A cs, rw_cells psegsUS m A cs -> (A + Z.of_nat (cells_size cs) <= ac_sp F + 72 \/ ac_sp F + 80 <= A) -> rw_cells psegsUS m' A cs)
        by (intros A cs H D; eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]).
      assert (ST' : stk psegsUS m' (ac_lo F) (ac_sp F)).
      { destruct BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _).
        eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]. }
      assert (SO' : stdout_file m' (ps_so st)).
      { destruct BASE as (_ & SO & _). destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes. split; [apply TR; [exact F1| cbn; lia]|]. split; [exact F2|]. split; [apply TR; [exact F3| cbn; lia]| auto]. }
      split; [| split; [| split; [| split]]].
      - split; [| split; [| split]].
        + exists (vcells c). split.
          * unfold VAT in V. apply TR; [exact V| rewrite vcells_size; unfold VSIZE, SU_V_OFF; lia].
          * apply Nat2Z.inj. rewrite vcells_size. reflexivity.
        + eapply statics0SU_frame_note; [exact S0| exact MU| exact WM| exact WN| exact GT].
        + eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor; [left; cbn; lia| constructor].
        + eapply BasePSU_frame_note; [exact AOK| exact BASE| exact HP| exact MU| exact WM| exact WN| exact MI'| exact ST'| exact SO'| exact CB].
      - split; [exists scr; apply TR; [exact SCR| cbn; lia]|].
        split; [exact BD'|].
        split; [exists line; apply TR; [exact LINE| cbn; unfold SU_S_OFF; lia]|].
        apply TR; [exact SAV| unfold SU_SAVES_OFF; lia].
      - exact SL.
      - unfold flags_slotsSU, flag_orRE in *. cbn [ps_af]. rewrite EF, FL.
        destruct (d_failed d); destruct any_failed; reflexivity.
      - eapply (presSU_of_munch_note F st []); [rewrite app_nil_r; exact HP| lia| lia| exact MU| exact WM| unfold SU_TR_FRAME; exact WN]. }
    unfold lregsSU, hregsSU, KLink.wz.
    assert (MEMI : mem_inv psegsUS m) by (destruct BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _); exact MEMI).
    assert (RR3 : 0 <= rep <= 3) by lia.
    assert (SPB : ac_sp F + SU_TR_FRAME <= 2^64) by (unfold SU_TR_FRAME; lia).
    assert (IMG : AddrUS.img_hi <= ac_sp F) by lia.
    apply (tr_RESU _ (ac_sp F) (ps_af s) rep (ac_k F) c m FR fc
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IMG SPB RR3 N1 V FW BD MEMI).
    all: intros m' HR BD' MU WM MI'; apply evt_done.
    all: destruct (POST m' BD' MU WM MI') as (P1 & P2 & P3 & P4 & P5).
    all: exists m', (PSLSU (flag_orRE (mv_failed c) (ps_af s))).
    all: refine (conj _ (conj P1 (conj P2 (conj P3 (conj P4 P5))))).
    - replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by lia.
      destruct (Z.eqb_spec (rep + 1) (k_repeats K)) as [E|E]; [lia| reflexivity].
    - replace (Z.land (pk_c0 (ac_k F)) 3) with (k_repeats K - 1) by lia.
      destruct (Z.eqb_spec (rep + 1) (k_repeats K)) as [E|E]; [reflexivity| lia].
  Qed.
End FragsSUproof.
