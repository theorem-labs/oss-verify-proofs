(* Machine-generated data computed from the task's compiled program image. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation fflag := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fflag.
Local Notation fk_fsize := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize.
Local Notation mkABlock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock.
Local Notation ABFake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake.

 
 
 
Record svregsSA : Type := SVRSA { sv27 : word; sv26 : word; sv25 : word; sv24 : word; sv23 : word; sv22 : word; sv21 : word;
                                  sv20 : word; sv19 : word; sv18 : word; sv9 : word; sv8 : word; sv1 : word }.
Definition sv_cellsSA (r : svregsSA) : list cell :=
  sa_saves_cells (sv27 r) (sv26 r) (sv25 r) (sv24 r) (sv23 r) (sv22 r) (sv21 r) (sv20 r) (sv19 r) (sv18 r) (sv9 r) (sv8 r) (sv1 r).
 
Record pslotsSA : Type := PSLSA { ps_af : Z; ps_rep : Z }.
Record spconstSA : Type := SPCSA { k_prog : list Z; k_cfg : list Z; k_repeats : Z; k_terse : bool; k_step_max : Z }.
Definition dconstSA (K : spconstSA) (d : DS) : Prop :=
  d_prog d = k_prog K /\ d_cfg d = k_cfg K /\ d_repeats d = k_repeats K /\ d_terse d = k_terse K /\ d_step_max d = k_step_max K.


Definition seed_ofSA (c1 : Z) : Z := Z.lxor SA_RNG_XOR c1.
 
Definition slots_invSA (F : actxA) (K : spconstSA) (k : saconst) : Prop :=
  0 <= pk_c0 k < 256
  /\ pk_cfg k = ac_cfg F /\ pk_pay k = ac_pay F
  /\ pk_pay_len k = zlength (k_prog K) /\ pk_cfg_len k = zlength (k_cfg K)
  /\ cfg_repeats (pk_c0 k) = k_repeats K /\ cfg_terse (pk_c0 k) = zb (k_terse K) /\ cfg_step_max (pk_c0 k) = k_step_max K
  /\ pk_seed k = seed_ofSA (nth 1 (k_cfg K) 0).
Definition flags_slotsSA (s : pslotsSA) (any_failed : bool) : Prop := ps_af s = zb any_failed.
Definition rep_slotSA (s : pslotsSA) (rep : Z) : Prop := ps_rep s = rep.



Definition fkprivSA (F : actxA) (m : word -> option byte) : Prop :=
  rw_cells psegsAS m (ac_fr F) sa_tr_fkhdr_cells
  /\ (exists j, rw_cells psegsAS m (ac_fr F + 24) [CB 8 j])
  /\ (exists j, rw_cells psegsAS m (ac_fr F + SA_V_OFF + SA_V_SIZE) [CB 136 j])
  /\ (exists line, rw_cells psegsAS m (ac_fr F + SA_TR_LINE) [CB 240 line])
  /\ (exists j, rw_cells psegsAS m (ac_fr F + SA_TR_LINE + SA_TR_LINE_SZ) [CB 984 j])
  /\ rw_cells psegsAS m (ac_fr F + fk_fsize SA_TR_FKC - 8) [C8 (wz (fflag (ac_L F) SA_TR_FKC (ac_fr F)))]
  /\ rw_cells psegsAS m (shadow_of (ac_fr F)) sa_tr_sh_hd_cells
  /\ rw_cells psegsAS m (shadow_of (ac_fr F) + SA_TR_SH_TL) sa_tr_sh_tl_cells.



Definition sprivSA (F : actxA) (SPE : Z) (k : saconst) (s : pslotsSA) (sv : svregsSA) (m : word -> option byte) : Prop :=
  (exists (X : sascr) (sh sn st : word) (pad : list byte),
     rw_cells psegsAS m (ac_sp F)
       (sa_tr_slot_cells (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X sh sn st pad))
  /\ (exists padc : list cell,
        Z.of_nat (cells_size padc) = SPE - SA_TR_FRAME - ac_sp F
        /\ rw_cells psegsAS m (ac_sp F + (SA_TR_FRAME - SA_TR_SAVES)) (padc ++ sv_cellsSA sv))
  /\ fkprivSA F m
  /\ shz0 psegsAS m (ac_sp F) (SPE - ac_sp F)
  /\ shw psegsAS m (ac_sp F) (SPE - ac_sp F).

 
 
 


Definition lregsSA (F : actxA) (SPE : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_sp F)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) x19 x20 x21 (wz SA_FNV_BASIS) (wz (shadow_of (ac_fr F))) (wz (V_A F + 576)) (wz (V_A F))
      (wz (V_A F + 192)) (wz 1) x28 x29 x30 x31.
 
Definition jregsSA (F : actxA) (SPE : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x27 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_sp F)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) x19 x20 x21 (wz SA_FNV_BASIS) (wz (shadow_of (ac_fr F))) (wz (V_A F + 576)) (wz (V_A F))
      (wz (V_A F + 192)) x27 x28 x29 x30 x31.
Lemma jregsSA_l : forall F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31,
  lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31
  = jregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 (wz 1) x28 x29 x30 x31.
Proof. reflexivity. Qed.
 
Definition hregsSA (F : actxA) (SPE : Z) (k : saconst) (rep : Z)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word) : bvmap 5 word :=
  lregsSA F SPE x1 x5 x6 x7 (wz rep) x11 x12 x13 x14 x15 x16 x17 x19 x20 (wz (pk_cfg_len k)) x28 x29 x30 x31.
 
Lemma lregsSA_slregsSA : forall F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31,
  lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31
  = slregsSA (ac_sp F) SPE SHB (shadow_of (ac_fr F)) (ac_fr F) x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x10 x11 x12 x13 x14
             x15 x16 x17 x19 x20 x21 x28 x29 x30 x31.
Proof.
  intros. unfold lregsSA, slregsSA, V_A, SA_VH_END, SA_VH_OFF, SA_V_OFF.
  replace (ac_fr F + 608) with (ac_fr F + 32 + 576) by lia. replace (ac_fr F + 224) with (ac_fr F + 32 + 192) by lia.
  reflexivity.
Qed.

 
 
 
 
Definition winFSA (F : actxA) (SPE : Z) (a : Z) : Prop :=
  (ac_sp F <= a < SPE) \/ (ac_fr F <= a < ac_fr F + fk_fsize SA_TR_FKC).
Definition winSpSA (F : actxA) (SPE : Z) (a : Z) : Prop := winFSA F SPE a.

 
 
 
Section Inv.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).

   
  Definition BaseSA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : word -> option byte) : Prop :=
    aef_cells psegsAS PAEF_BLOCK PAEF_EXT m d
    /\ stdout_file m (psa_so st)
    /\ bytes_at psegsAS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsAS m (ac_cfg F) (to_bytes (d_cfg d))
    /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
    /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
    /\ rw_cells psegsAS m RERRNO_A [C4 (wz (DslZlibS.zt_errno (d_t d)))] /\ astdout_ptr_cells m
    /\ mem_inv psegsAS m /\ stk psegsAS m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
    /\ RtCellsA.rt_cellsA m
    /\ stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A /\ stk_shw psegsAS m (ac_sp F) ARM_STACK_A
    /\ glob_shzSA m
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG m
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m (DslZlibS.zt_sys (d_t d))
    /\ sbufs_cellsA m.

  

  Definition statics0SA (m : word -> option byte) : Prop :=
    (exists armed : Z, 0 <= armed < 256 /\ rw_cells psegsAS m AddrAS.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
    /\ rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegsAS m AddrAS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz 0)] /\ rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz 0)]
    /\ rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz 0)] /\ rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz 0)].

   
  Definition RepHeadSA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : word -> option byte) : Prop :=
    (exists vjunk : list cell, rw_cells psegsAS m (V_A F) vjunk /\ cells_size vjunk = 648%nat)
    /\ shz0 psegsAS m (V_A F) SA_V_SIZE /\ statics0SA m
    /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m /\ BaseSA F RNG d st m
    /\ vhull_okA RNG m (V_A F).

  

  Definition BegunSA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : word -> option byte) : Prop :=
    exists (c : vmc) (LA : list ablk3) (armed : Z) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      VAT psegsAS m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsAS m (mv_arena c) (d_arena d) LA
      /\ d_arena d = [(p4, SA_ZSZ_C); (p3, SA_ZSZ_C); (p2, SA_ZSZ_B); (p1, SA_ZSZ_A)]
      /\ LA = [(p4, A4, SA_ZSZ_C); (p3, A3, SA_ZSZ_C); (p2, A2, SA_ZSZ_B); (p1, A1, SA_ZSZ_A)]
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ rw_cells psegsAS m (A1 + 16) [CB (Z.to_nat (SA_ZSZ_A - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (SA_ZSZ_A - 16)))]
      /\ rw_cells psegsAS m (A2 + 16) [CB (Z.to_nat (SA_ZSZ_B - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (SA_ZSZ_B - 16)))]
      /\ rw_cells psegsAS m (A3 + 16) [CB (Z.to_nat (SA_ZSZ_C - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (SA_ZSZ_C - 16)))]
      /\ rw_cells psegsAS m (A4 + 16) [CB (Z.to_nat (SA_ZSZ_C - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (SA_ZSZ_C - 16)))]
      /\ 0 <= armed < 256 /\ rw_cells psegsAS m AddrAS.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]
      /\ rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)]
      /\ rw_cells psegsAS m AddrAS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
      /\ rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz (A2 + 16))]
      /\ rw_cells psegsAS m AddrAS.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegsAS m AddrAS.d_sc_win [C8 (wz (A4 + 16))]
      /\ shz0 psegsAS m (V_A F) SA_V_SIZE /\ BaseSA F RNG d st m /\ vhull_okA RNG m (V_A F).

   
  Definition EndedSA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : word -> option byte) : Prop :=
    exists (c : vmc) (LA : list ablk3),
      VAT psegsAS m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsAS m (mv_arena c) (d_arena d) LA
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ statics0SA m /\ shz0 psegsAS m (V_A F) SA_V_SIZE /\ BaseSA F RNG d st m /\ vhull_okA RNG m (V_A F).

   
  Definition FreedSA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : word -> option byte) : Prop :=
    exists (c : vmc),
      VAT psegsAS m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\ 0 <= mv_arena c < 2^64
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m
      /\ statics0SA m /\ shz0 psegsAS m (V_A F) SA_V_SIZE /\ BaseSA F RNG d st m /\ vhull_okA RNG m (V_A F).

   
  Definition SummedSA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : word -> option byte) : Prop :=
    FreedSA F RNG d st m /\ d_arena d = [] /\ d_live d = 0.
End Inv.

 
 
 


Definition SA_START_OFF : Z := 128.
Definition TR_STACK_SA : Z := SA_TR_FRAME + ARM_STACK_A.



Definition spctx_okSA {rc : runConstT} (F : actxA) (K : spconstSA) (SPE : Z) : Prop :=
  actx_okA F
  /\ In (mkABlock (ABFake SA_TR_FKC) (ac_fr F) (fk_fsize SA_TR_FKC)) (ac_fk F)
  /\ (forall a n, ~ In (mkABlock (ABFake SA_DS_FKC) a n) (ac_fk F))
  /\ ac_sp F = sa_tr_s1 SPE /\ SPE mod 16 = 0 /\ SPE <= ac_ab F
  /\ ab3_addr (ac_buf F) < ac_cfg F /\ ac_cfg F + zlength (k_cfg K) <= ac_pay F
  /\ ac_pay F + zlength (k_prog K) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
  /\ ab3_size (ac_buf F) <= 2^26 /\ ab3_size (ac_buf F) mod 8 = 0
  /\ Forall (fun b => 0 <= b < 256) (k_prog K) /\ Forall (fun b => 0 <= b < 256) (k_cfg K)
  /\ 1 <= k_repeats K <= 4
  /\ (k_step_max K = 1024 \/ k_step_max K = 4096 \/ k_step_max K = 16384 \/ k_step_max K = 65536)
  /\ SPE + SA_START_OFF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_sp0 (ac_L F)
  /\ ac_sp F = ac_s1 F + SA_DS_FRAME.



Lemma spctx_tr_stackSA : forall {rc : runConstT} (F : actxA) (K : spconstSA) (SPE : Z),
  spctx_okSA F K SPE -> ac_lo F + TR_STACK_SA <= SPE.
Proof.
  intros rc F K SPE (AO & _ & _ & ES & A16 & _).
  destruct AO as (_ & A2 & A3 & _).
  pose proof ATOP_range as [TP _]. unfold ATOP_MIN in TP.
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  assert (H512 : 512 <= SPE).
  { destruct (Z_lt_le_dec SPE 512) as [L|L]; [|exact L]. exfalso.
    assert (N : sa_tr_s1 SPE < 0) by (unfold sa_tr_s1, SA_TR_FRAME; apply Z.land_neg; lia).
    lia. }
  destruct (sa_tr_s1_cases SPE H512 A16) as ([E|E] & _); unfold TR_STACK_SA, SA_TR_FRAME; lia.
Qed.



Lemma sm_free4_of_none : forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock),
  (forall a n, ~ In (mkABlock (ABFake SA_DS_FKC) a n) LB) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free L LB SA_DS_FKC.
Proof.
  intros L LB H. exists 0. split; [| apply H].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_nframes, SA_DS_FKC. split; [lia | apply Z.pow_pos_nonneg; lia].
Qed.
Lemma spctx_sm_free4SA : forall {rc : runConstT} (F : actxA) (K : spconstSA) (SPE : Z),
  spctx_okSA F K SPE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) SA_DS_FKC.
Proof. intros rc F K SPE (_ & _ & H & _). exact (sm_free4_of_none (ac_L F) (ac_fk F) H). Qed.

 
 
 
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC.



Definition SA_TR_MALLOC_RAS : list Z :=
  [(addr! (AddrAS.f_target_run + 0x47c)); (addr! (AddrAS.f_target_run + 0x524));
   (addr! (AddrAS.f_target_run + 0x5c0)); (addr! (AddrAS.f_target_run + 0x654))].
Definition SA_TR_FREE_RA : Z := (addr! (AddrAS.f_target_run + 0x15d4)).



Definition atr_unwSA (L : alayout) (sp ra : word) : list Z :=
  if bv_unsigned sp + 16 <? al_top L then [bv_unsigned ra] else [].
 
Definition atr_cstopSA (L : alayout) (sp s0 : word) : Prop :=
  ~ (bv_unsigned sp < bv_unsigned s0 /\ bv_unsigned s0 < al_top L - 16 /\ bv_unsigned s0 mod 8 = 0).

 
Definition unw_okSA (F : actxA) (SPE : Z) (sv : svregsSA) : Prop :=
  4096 <= bv_unsigned (sv1 sv) /\ bv_unsigned (sv1 sv) <> AMALLOC_PC
  /\ bv_unsigned (sv1 sv) <> AFREE_PC
  /\ atr_cstopSA (ac_L F) (wz SPE) (sv8 sv)
  /\ (forall r, In r SA_TR_MALLOC_RAS ->
        In (AMALLOC_PC :: r :: atr_unwSA (ac_L F) (wz SPE) (sv1 sv))
           (al_U (ac_L F)))
  /\ In (AFREE_PC :: SA_TR_FREE_RA :: atr_unwSA (ac_L F) (wz SPE) (sv1 sv))
        (al_U (ac_L F)).



Definition statics_liveSA (m : word -> option byte) : Prop :=
  (exists armed : Z, 0 <= armed < 256 /\ rw_cells psegsAS m AddrAS.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
  /\ rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)]
  /\ (exists ih : list byte, rw_cells psegsAS m AddrAS.d_ihdr [CB 48 ih]).
