(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksSFacts ZHooksS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA DeflPremA TreesApiF6a FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA A_d2wStmt ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcKitA ZcC2EntA1 ZcC2EntA4 ZcC2EpiA ZcC2TopA0 ZcC2TopA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a ShadowE1 ShadowSym CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState CellBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2KeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.LiaTuning.dlia.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module BK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module S6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.

Lemma imgsh_keep_of_wmono : forall {rc : runConstT} (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.CompressClientShadowAU.keep m m'.
Proof.
  intros rc m m' W A n HW _.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono in W.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wr_at in *.
  destruct HW as (H0 & H1 & H). split; [exact H0|]. split; [exact H1|].
  intros i Hi. apply W. exact (H i Hi).
Qed.

 
Definition ZC_STACK_Z : Z := CompressClientStmtAU.ZC_STACK_A - 64.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import CompressWrapWalkA.


 
 
 
Section Inner.
  Context {rc : runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Variable RESV : list (Z * Z).

   
  Definition zc_preK (K : Z) (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m : mem) (errv ra sp tp : word) (fc : bv 32) (lo : Z) (MALLOCS FREES : list Z) (vp : Z) : Prop :=
    AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_ciA CI
    /\ LibRepA.lbl_relA (d_blocks d) LBL /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + CompressClientStmtAU.ZC_TICKS_A < 2^31
    /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\ ids_ok (d_blocks d) (d_alloc_n d)
    /\ AFake_iface.afake_rng L RNG
    /\ uar_on psegsAUS m /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 2
    /\ mem_inv psegsAUS m /\ RtCellsA.rt_cellsA m /\ rw_cells psegsAUS m RERRNO_A [C4 errv]
    /\ stk psegsAUS m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + K <= bv_unsigned sp
    /\ bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L /\ bv_unsigned sp mod 16 = 0
    /\ stk_shz0 psegsAUS m (bv_unsigned sp) K /\ ShadowWrA.stk_shw psegsAUS m (bv_unsigned sp) K
    /\ tp = wz RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; r]
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)) MALLOCS
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)
    /\ Forall (fun r => In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; r]
                          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L)) FREES
    /\ bytes_at psegsAUS m vp [Z_to_bv 8 49]
    /\ (exists vk, u8ro psegsAUS m (shadow_of vp) [Z_to_bv 8 vk] /\ addr_ok vp vk /\ 0 <= vk < 256)
    /\ rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo)
    /\ rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo)
    /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo).

   
  Definition zc_postK (K : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout)
      (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
      (output_errno : word) (lo dst dcap dlc slc : Z) (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (s' : PStateA)
      (RNG' : footprint) (ms' : machine_state) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk L RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc'
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + CompressClientStmtAU.ZC_TICKS_A
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegsAUS m' /\ RtCellsA.rt_cellsA m' /\ rw_cells psegsAUS m' RERRNO_A [C4 output_errno]
      /\ CompressClientShadowAU.keep m m'
      /\ stk psegsAUS m' lo (bv_unsigned sp)
      /\ stk_shz0 psegsAUS m' (bv_unsigned sp) K
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ CompressClientStmtAU.zcXA dst dcap dlc slc a ->
            m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegsAUS m' dst [CB (length out) (Stdio.to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegsAUS m' dlc [C8 (wz dlen')]
      /\ (slc <> 0 -> rw_cells psegsAUS m' slc [C8 (wz slen')])
      /\ -2^31 <= rcv < 2^31 /\ dlen' = zlength out /\ 0 <= slen' < 2^64.

  

  Definition zc_cbufsZ (RNG : footprint) (m : mem) (LB : list ablk3) (FK : list ablock) (sp : word)
      (dst dlc src dlen : Z) (inb : list Z) (junk : list byte) : Prop :=
    bytes_at psegsAUS m src (Stdio.to_bytes inb) /\ Forall (fun b => 0 <= b < 256) inb /\ zlength inb < 2^31 /\ 0 < src
    /\ rw_cells psegsAUS m dst [CB (Z.to_nat dlen) junk] /\ 0 <= dlen < 2^31 /\ 0 < dst
    /\ rw_cells psegsAUS m dlc [C8 (wz dlen)] /\ dlc mod 8 = 0
    /\ CompressClientStmtAU.zc_clientA AI LB FK (bv_unsigned sp) (src - 1) (zlength inb + 1)
    /\ CompressClientStmtAU.zc_clientA AI LB FK (bv_unsigned sp) (dst - 1) (dlen + 1)
    /\ CompressClientStmtAU.zc_clientA AI LB FK (bv_unsigned sp) dlc 8
    /\ (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) /\ (dlc + 8 <= dst \/ dst + dlen <= dlc)
    /\ (dlc + 8 <= src \/ src + zlength inb <= dlc)
    /\ AddrAUS.img_hi <= src - 1 /\ AddrAUS.img_hi <= dst - 1 /\ AddrAUS.img_hi <= dlc
    /\ src + zlength inb <= 2^47 /\ dst + dlen <= 2^47 /\ dlc + 8 <= 2^47
    /\ ZdStmtA.slice_okA RNG m src (Z.max 1 (zlength inb)) /\ ZdStmtA.slice_okA RNG m dst (Z.max 1 dlen)
    /\ (shz0 psegsAUS m dlc 8 /\ amem_rng dlc 8 /\ rng RNG dlc 8 /\ rng RNG (dlc / 2 ^ 3 + 2147450880) 1)
    /\ (exists p A n, In (p, A, n) LB /\ A <= src - 1 /\ src + zlength inb <= A + n)
    /\ (exists p A n, In (p, A, n) LB /\ A <= dst - 1 /\ dst + dlen <= A + n)
    /\ dlc = bv_unsigned sp.

  

  Definition compress2z_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen level : Z) (inb : list Z) (junk : list byte) (errv : word),
      zc_preK ZC_STACK_Z L RNG d s LB LBL FK m errv ra sp tp fc lo CompressClientStmtAU.ZC_DMALLOCS A_d2wStmt.D2W_FREE_RAS
        CompressClientStmtAU.ZC_VER_C ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      zc_cbufsZ RNG m LB FK sp dst dlc src dlen inb junk -> -1 <= level <= 9 ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
           zc_postK ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m (if (ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d)) then wz 12 else errv) lo dst dlen dlc 0
             rcv out dlen' 0 d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) (wz level) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz ZcC2EntA1.pcz_c2) fc None m (seg_rom psegsAUS)).
End Inner.

 
 
 
Lemma bvu64 : forall w : word, 0 <= bv_unsigned w < 2 ^ 64.
Proof.
  intros w. pose proof (bv_unsigned_in_range 64 w) as R. unfold bv_modulus in R.
  change (2 ^ Z.of_N 64) with (2 ^ 64) in R. exact R.
Qed.

 
Lemma img_cells_agreeW : forall (m m' : mem) W A cs, rw_cells psegsAUS m A cs -> agree_out W m m' ->
  (forall A n, 0 <= A -> A + n <= AddrAUS.img_hi -> disj_franges W A n) ->
  0 <= A -> A + Z.of_nat (Cells.cells_size cs) <= AddrAUS.img_hi -> rw_cells psegsAUS m' A cs.
Proof.
  intros m m' W A cs H AG IMG HA0 HAn. eapply (ShadowKitA.rw_cells_agree psegsAUS _ m m'); [exact H| exact AG|].
  intros x Hx. apply (IMG A (Z.of_nat (Cells.cells_size cs)) HA0 HAn). lia.
Qed.

Lemma aef_cells_agreeW : forall (m m' : mem) (d : DS) W, aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d ->
  agree_out W m m' -> (forall A n, 0 <= A -> A + n <= AddrAUS.img_hi -> disj_franges W A n) ->
  aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros m m' d W AEF AG IMG.
  assert (EPB : PAEF_BLOCK + 24 <= AddrAUS.img_hi /\ PAEF_EXT + 4096 <= AddrAUS.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= PAEF_EXT)
    by (vm_compute; repeat split; discriminate).
  destruct AEF as (A1 & A2 & A3 & (rest & Hr & A4)).
  assert (B1 := img_cells_agreeW m m' W _ _ A1 AG IMG ltac:(lia) ltac:(cbn; lia)).
  assert (B2 := img_cells_agreeW m m' W _ _ A2 AG IMG ltac:(lia) ltac:(cbn; lia)).
  assert (B3 := img_cells_agreeW m m' W _ _ A3 AG IMG ltac:(lia) ltac:(cbn; lia)).
  assert (B4 := img_cells_agreeW m m' W _ _ A4 AG IMG ltac:(lia) ltac:(cbn; lia)).
  exact (conj B1 (conj B2 (conj B3 (ex_intro _ rest (conj Hr B4))))).
Qed.

 
Lemma wr_at_pwW : forall (m m' : mem) A n, Mem.wr_at psegsAUS m A n ->
  (forall x : word, A <= bv_unsigned x < A + n -> wview psegsAUS m x <> None -> wview psegsAUS m' x <> None) ->
  Mem.wr_at psegsAUS m' A n.
Proof.
  intros m m' A n (H0 & H1 & H) K. split; [exact H0|]. split; [exact H1|].
  intros i Hi. apply K; [rewrite Mem.wa_unsigned by lia; lia| exact (H i Hi)].
Qed.

 
Lemma rw8_of_wrW : forall (m : mem) a v, Mem.wr_at psegsAUS m a 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m a 8 v ->
  rw_cells psegsAUS m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v W C. pose proof W as (W0 & W1 & _). split; [| exact W].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.

 
Lemma slice_okA_frame : forall RNG (m m' : mem) A k W, ZdStmtA.slice_okA RNG m A k -> agree_out W m m' ->
  (forall x : word, m x <> None -> m' x <> None) ->
  (forall P n, A <= P -> P + n <= A + k -> 0 < n -> disj_franges W (shadow_of P) (Z.of_nat (nshz P n))) ->
  ZdStmtA.slice_okA RNG m' A k.
Proof.
  intros RNG m m' A k W SL AG G DJ P n H1 H2 H3.
  destruct (SL P n H1 H2 H3) as (S & (W1 & W2 & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RR & WS).
  pose proof W1 as W1'. unfold amem_rng, SHB, HIGHMEM_LO in W1'.
  split; [| split; [| split]].
  - exact (ShadowE1.shz_agree psegsAUS W m m' P n ltac:(lia) H3 AG (DJ P n H1 H2 H3) S).
  - split; [exact W1|]. split; [exact W2|]. exists RLO, RHI. do 4 (split; [assumption|]).
    exact (IbRt6a.shw_grow m m' _ _ G SW).
  - exact RR.
  - exact WS.
Qed.

 
Lemma stk_keep_grow : forall (m m' : mem) lo hi, stk psegsAUS m lo hi -> AddrAUS.img_hi <= lo -> hi <= 2 ^ 64 ->
  (forall a, lo <= a < hi -> m' (Mem.wa a) = m (Mem.wa a)
                              /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None)) ->
  stk psegsAUS m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) Hlo Hhi K. split; [lia|]. split; [lia|]. intros a Ha.
  destruct (H a ltac:(lia)) as (W & b & B). destruct (K a Ha) as (E & G).
  split; [exact (G W)|].
  rewrite ref_mrd_overlay in B by (rewrite Mem.wa_unsigned by lia; lia).
  exists b. rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia). rewrite E. exact B.
Qed.

 
Lemma zcXA_out : forall dst dcap dlc a, AddrAUS.img_hi <= a -> ~ (dst <= a < dst + dcap) -> ~ (dlc <= a < dlc + 8) ->
  ~ CompressClientStmtAU.zcXA dst dcap dlc 0 a.
Proof.
  intros dst dcap dlc a Ha H1 H2 X. unfold CompressClientStmtAU.zcXA, A_hookStmt.hook_XA in X.
  assert (E : PAEF_BLOCK + 12 <= AddrAUS.img_hi /\ AddrAUS.d_fa_n + 4 <= AddrAUS.img_hi /\ RERRNO_A + 4 <= AddrAUS.img_hi)
    by (vm_compute; repeat split; discriminate).
  destruct X as [X|[X|[(X0 & _)|[[X|X]|X]]]]; [lia | lia | exact (X0 eq_refl) | lia | lia | lia].
Qed.

 
Lemma implMDA_post_evtW : forall {rc : runConstT} {A} RNG (c : Monad.M PStateA A) s
    (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  implMDA RNG c s Q' ms ->
  (forall a s' RNG' ms', Q' a s' RNG' ms' -> evtF psegsAUS RNG' (Q a s' RNG') ms') ->
  implMDA RNG c s Q ms.
Proof.
  intros rc A RNG c s Q Q' ms H HQ. unfold ImplA.implMDA in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.SysStepF.implF_epost_evtF; [exact H|].
  intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
Qed.

 
Lemma client_below_sp {rc : runConstT} : forall (AI : AM.AMallocIface) L RNG st LBk (m : mem) SP lo a,
  AM.AHEAP AI L RNG st LBk m -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo ->
  AM.aclient_addr (AM.aci AI) LBk SP a -> a < SP -> a < lo.
Proof.
  intros AI L RNG st LBk m SP lo a AH ATL HHI HC Ha.
  pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
  destruct HC as [H|[(iv & Hiv & H1 & H2)|[(b & Hb & H1 & H2)|(a' & Ha' & ->)]]].
  - lia.
  - pose proof (AM.AI_aci_img AI iv Hiv). unfold AB.AIMG_HI in *. lia.
  - pose proof (AM.AI_block_bounds AI _ _ _ _ _ b AH Hb) as (_ & _ & B3). lia.
  - assert (A47 : 0 <= a' < 2 ^ 47).
    { destruct Ha' as [X|[(iv & Hiv & X1 & X2)|(c & A & n & Hin & X)]].
      - split; [lia | exact (proj2 X)].
      - pose proof (AM.AI_aci_img AI iv Hiv). pose proof (AM.AI_aci_lo AI iv Hiv). unfold AB.AIMG_HI in *. lia.
      - pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hin) as (B1 & B2 & B3). cbn in B1, B2, B3.
        unfold AB.AIMG_HI in B1. lia. }
    unfold AsanEmbed.shad, AsanEmbed.ASHOFF, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia.
Qed.

 
 
 
Local Lemma before_call {rc : runConstT} {T} R (c : Monad.M PStateA T) s Q P ms :
  evtF psegsAUS R P ms -> (forall ms', P ms' -> implMDA R c s Q ms') -> implMDA R c s Q ms.
Proof. intros H K. unfold ImplA.implMDA in *. eapply ITreeAU2.implF_evtF; [exact H|exact K]. Qed.

Section Gen.
  Context {rc : runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Variable RESV : list (Z * Z).
   
  Variables (pcw pcwr : Z) (A4 : word -> word).
  Hypothesis RETW : ret_pc (zw pcwr) = zw pcwr.
  Hypothesis EVENW : bv_unsigned (zw pcwr) mod 2 = 0.
  Hypothesis PRO : wrap_pro pcw pcwr A4.
  Hypothesis EPI : wrap_epi pcwr.

   
  Theorem wrap_of_z : compress2z_stmtA AI RESV ->
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src dlen level : Z) (inb : list Z) (junk : list byte) (errv : word),
      CompressClientStmtAU.zc_preA_e AI RESV L RNG d s LB LBL FK m errv ra sp tp fc lo CompressClientStmtAU.ZC_DMALLOCS A_d2wStmt.D2W_FREE_RAS
        CompressClientStmtAU.ZC_VER_C ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      CompressClientStmtAU.zc_cbufsA AI RNG m LB FK sp dst dlc src dlen inb junk -> -1 <= level <= 9 -> A4 a4 = wz level ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
           CompressClientStmtAU.zc_postA_e AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m errv (ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d)) lo dst dlen dlc 0
             rcv out dlen' 0 d' s' RNG' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz pcw) fc None m (seg_rom psegsAUS)).
  Proof.
    intros INNER.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src dlen level inb junk errv PRE TT DC CK BUF LV A4E.
    destruct PRE as (AH & ARS & HCI & LBR & AEF & DS32 & DAN & DAT & DCF & IDS & RFK & UAR & SMF & MI & RT & ERR & STK
                     & ATL & HHI & LOSP & SPT & SP16 & SZ & SW & TP & RA2 & FRM & MAL & MAL0 & FRE & VB & VS & RLO & RLS
                     & RIM & RIS).
    destruct BUF as (INB & INBB & INL & SRC0 & DSTC & DL & DST0 & DLC & D8 & CSRC & CDST & CDLC & AP1 & AP2 & AP3
                     & SRCI & DSTI & DLCI & SRC47 & DST47 & DLC47 & SLS & SLD & SLC & HBS & HBD & HBC).
    set (LBk := map to_ablock (LB ++ LBL) ++ FK) in *.
    set (SP := bv_unsigned sp) in *.
    pose proof (bvu64 sp) as SPb. fold SP in SPb.
    pose proof (AM.AI_layout AI _ _ _ _ _ AH) as (Ly1 & Ly2 & Ly3 & Ly4 & _ & _ & AF1 & AF2).
    pose proof (AM.AI_zone AI _ _ _ _ _ AH) as (_ & ZF).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    let v := eval vm_compute in AddrAUS.img_hi in assert (Eih : AddrAUS.img_hi = v) by reflexivity.
    pose proof HHI as HHI'. unfold HIGHMEM_LO in HHI'. pose proof LOSP as LOSP'. unfold CompressClientStmtAU.ZC_STACK_A in LOSP'.
    unfold AB.AIMG_HI in AF1.
    pose proof (ZIface.zlength_nonneg inb) as ZIN.
     
    destruct HBC as (fc0 & FA0 & fk0 & HFK & HF1 & HF2).
    assert (HFKb : In (AB.mkABlock (AB.ABFake fc0) FA0 fk0) LBk) by (apply in_or_app; right; exact HFK).
    pose proof (ZF fc0 FA0 fk0 HFKb) as (ZF1 & ZF2 & _).
    assert (DLO : dlc + 8 <= lo) by lia.
     
    assert (SRCB : src + zlength inb <= ATOP).
    { destruct HBS as (p & A & n & Hin & H1 & H2).
      assert (Hb : In (to_ablock (p, A, n)) LBk)
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3. lia. }
    assert (DSTB : dst + dlen <= ATOP).
    { destruct HBD as (p & A & n & Hin & H1 & H2).
      assert (Hb : In (to_ablock (p, A, n)) LBk)
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
      pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3. lia. }
     
    pose proof (SLC dlc 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (DSZ & DWIN & DRNG & DWSR).
    assert (DD : 0 <= dlc / 2 ^ 3 /\ dlc / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
    assert (ESD : shadow_of dlc = dlc / 2 ^ 3 + 2147450880) by apply ShadowSym.shadow_of_div.
    assert (SD0 : m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
    { destruct DSZ as (r & Hr & U). unfold shz_bytes in U.
      replace (nshz dlc 8) with 1%nat in U
        by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
      destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
      rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
      exact U. }
    assert (RDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1).
    { unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in DWSR.
      rewrite !Z.shiftr_div_pow2 in DWSR by lia. change (2 ^ 3) with 8 in *.
      eapply rng_sub; [exact DWSR | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]. }
    assert (DMAP : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m x <> None).
    { destruct DLC as (_ & W). cbn [Cells.cells_size Cells.csize] in W.
      exact (ZdDeflRepA.mapped_of_wr_atA m dlc 8 W ltac:(right; lia)). }
     
    match goal with |- implMDA ?R ?C ?S ?Q ?MS0 =>
      refine (before_call R C S Q (fun ms => implMDA R C S Q ms) MS0 _ (fun ms' H => H)) end.
    refine (PRO _ RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz src) (wz (zlength inb)) a4
              a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dlc dlen MI RT STK HHI ltac:(lia) ltac:(lia) SP16
              ltac:(eapply rng_sub; [exact RLO | lia | lia]) RIM DLCI DLO D8 ltac:(lia) DLC SLC _).
    intros m1 x15 MI1 RTC1 C32 C24 C16 C8 AG1 G1.
    apply evtF_done. rewrite A4E.
    assert (AGW : agree_out [(SP - 32, 32)] m m1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (IMGK : forall A n, 0 <= A -> A + n <= AddrAUS.img_hi -> disj_franges [(SP - 32, 32)] A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. lia. }
    assert (IOT : ZcC2KeepA.img_sh_out [(SP - 32, 32)]).
    { intros x Hx Hin. cbn [in_franges] in Hin. unfold shadow_of, SHB in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia.
      change (2 ^ 3) with 8 in Hx. Z.div_mod_to_equations. lia. }
     
    assert (SHO : forall P n, 0 <= P -> P + n <= 2 ^ 47 -> 0 < n -> disj_franges [(SP - 32, 32)] (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n HP0 HPn Hn x Hx Hin. cbn [in_franges] in Hin. unfold nshz, shadow_of, SHB in Hx.
      rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    assert (USP : bv_unsigned (zw (SP - 32)) = SP - 32) by (apply u_zw_small; lia).
     
    assert (HA1 : AHEAPa L RNG (psa_m s) LBk m1).
    { eapply (AM.AI_frame AI L RNG (psa_m s) _ m m1 [(SP - 32, SP)] AH).
      - intros x Hx. cbn [outside] in Hx. apply AG1. lia.
      - exact (ShadowKitA.wmono_grow _ m m1 G1).
      - constructor; [| constructor]. cbn [fst snd]. left. left. split; lia. }
    pose proof (ZcC2KeepA.trees_tab_agreeA _ m m1 AGW IOT TT) as TT1.
    pose proof (ZcC2KeepA.ck_tabs_agreeA _ m m1 AGW IOT CK) as CK1.
    assert (DC1 : DeflPremA.dcfg_okA m1).
    { pose proof DC as (_ & DCS). split; [exact (AM.AI_relro AI _ _ _ _ _ HA1)|].
      eapply (ZcC2KeepA.img_shz0_agree _ m m1); [exact AGW| exact IOT| vm_compute; discriminate| reflexivity
                                                | vm_compute; discriminate| exact DCS]. }
     
    assert (PREK : zc_preK AI RESV ZC_STACK_Z L RNG d s LB LBL FK m1 errv (zw pcwr) (zw (SP - 32)) tp fc lo
                     CompressClientStmtAU.ZC_DMALLOCS A_d2wStmt.D2W_FREE_RAS CompressClientStmtAU.ZC_VER_C).
    { unfold zc_preK. rewrite !USP. fold LBk.
      pose proof RTC1 as (_ & UAR1 & _).
      split; [exact HA1|]. split; [exact ARS|]. split; [exact HCI|]. split; [exact LBR|].
      split; [exact (aef_cells_agreeW m m1 d _ AEF AGW IMGK)|].
      split; [exact DS32|]. split; [exact DAN|]. split; [exact DAT|]. split; [exact DCF|]. split; [exact IDS|].
      split; [exact RFK|]. split; [exact UAR1|]. split; [exact SMF|]. split; [exact MI1|]. split; [exact RTC1|].
      split.
      { pose proof ERR as HE.
        apply (img_cells_agreeW m m1 _ _ _ HE AGW IMGK); [vm_compute; discriminate | cbn; vm_compute; discriminate]. }
      split; [exact (ZcC2TopA0.stk_growZ m m1 lo SP (SP - 32) STK G1 ltac:(lia) ltac:(lia))|].
      split; [exact ATL|]. split; [exact HHI|]. split; [unfold ZC_STACK_Z, CompressClientStmtAU.ZC_STACK_A; lia|].
      split; [lia|]. split; [Z.div_mod_to_equations; lia|].
      split.
      { unfold stk_shz0 in SZ |- *. unfold ZC_STACK_Z, CompressClientStmtAU.ZC_STACK_A in *.
        assert (S0 : shz0 S6.s6a_segs m (SP - 32 - (65536 - 64)) (65536 - 64)).
        { exact (ShadowKitA.shz0_sub psegsAUS m (SP - 65536) 65536 (SP - 32 - (65536 - 64)) (65536 - 64)
                   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ). }
        eapply (ShadowE1.shz0_agree S6.s6a_segs _ m m1); [exact AGW | | exact S0].
        apply SHO; lia. }
      split.
      { unfold ShadowWrA.stk_shw, ShadowWrA.shw in SW |- *. unfold ZC_STACK_Z, CompressClientStmtAU.ZC_STACK_A in *.
        apply (wr_at_pwW m m1).
        - destruct SW as (W0 & W1 & W). unfold nshz, shadow_of, SHB in *.
          rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
          rewrite Z2Nat.id in * by (Z.div_mod_to_equations; lia).
          split; [dlia_l|]. split; [Z.div_mod_to_equations; lia|].
          intros i Hi. replace ((SP - 32 - (65536 - 64)) / 8 + 2147450880 + i)
            with ((SP - 65536) / 8 + 2147450880 + (i + 4)) by (Z.div_mod_to_equations; lia).
          apply W. Z.div_mod_to_equations; lia.
        - intros x Hx Hw. exact (ShadowKitA.wmono_grow _ m m1 G1 x Hw). }
      split; [exact TP|]. split; [exact EVENW|]. split; [exact FRM|].
      split; [exact MAL|]. split; [exact MAL0|]. split; [exact FRE|].
      assert (EVP : 0 <= CompressClientStmtAU.ZC_VER_C /\ CompressClientStmtAU.ZC_VER_C + 1 <= AddrAUS.img_hi) by (vm_compute; split; discriminate).
      split.
      { eapply (ShadowKitA.bytes_at_agree psegsAUS _ m m1); [exact VB| exact AGW|]. intros i Hi. cbn in Hi.
        apply (IMGK CompressClientStmtAU.ZC_VER_C 1); lia. }
      split.
      { destruct VS as (vk & HU & Hk1 & Hk2). exists vk. split; [| split; assumption].
        eapply (ShadowKitA.bytes_at_agree psegsAUS _ m m1); [exact HU| exact AGW|]. intros i Hi. cbn in Hi.
        replace i with 0%nat by lia. rewrite Z.add_0_r. intros Hin. cbn [in_franges] in Hin.
        unfold shadow_of, SHB in Hin. rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
        Z.div_mod_to_equations. lia. }
      split; [exact RLO|]. split; [exact RLS|]. split; [exact RIM|]. exact RIS. }
     
    assert (BUFZ : zc_cbufsZ AI RNG m1 LB FK (zw (SP - 32)) dst (SP - 32) src dlen inb junk).
    { unfold zc_cbufsZ. rewrite !USP.
      split.
      { eapply (ShadowKitA.bytes_at_agree psegsAUS _ m m1); [exact INB| exact AGW|]. intros i Hi Hin.
        cbn [in_franges] in Hin. unfold Stdio.to_bytes in Hi. rewrite length_map in Hi. unfold zlength in *. lia. }
      split; [exact INBB|]. split; [exact INL|]. split; [exact SRC0|].
      split.
      { eapply (ShadowKitA.rw_cells_agree psegsAUS _ m m1); [exact DSTC| exact AGW|]. intros x Hx Hin.
        cbn [in_franges] in Hin. cbn [Cells.cells_size Cells.csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
        lia. }
      split; [exact DL|]. split; [exact DST0|].
      split.
      { apply rw8_of_wrW; [| exact C32].
        pose proof (ZcC2TopA0.stk_growZ m m1 lo SP SP STK G1 ltac:(lia) ltac:(lia)) as (_ & _ & SK).
        split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (SK (SP - 32 + i) ltac:(lia))). }
      split; [Z.div_mod_to_equations; lia|].
      split; [intros x Hx; exact (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 32) x ltac:(lia) (CSRC x Hx))|].
      split; [intros x Hx; exact (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 32) x ltac:(lia) (CDST x Hx))|].
      split; [intros x Hx; left; lia|].
      split; [exact AP1|]. split; [right; lia|]. split; [right; lia|].
      split; [exact SRCI|]. split; [exact DSTI|]. split; [lia|].
      split; [exact SRC47|]. split; [exact DST47|]. split; [lia|].
      split; [apply (slice_okA_frame RNG m m1 _ _ _ SLS AGW G1); intros P n H1 H2 H3; apply SHO; lia|].
      split; [apply (slice_okA_frame RNG m m1 _ _ _ SLD AGW G1); intros P n H1 H2 H3; apply SHO; lia|].
      split.
      { split.
        - unfold stk_shz0 in SZ. unfold CompressClientStmtAU.ZC_STACK_A in SZ.
          assert (S0 : shz0 S6.s6a_segs m (SP - 32) 8)
            by exact (ShadowKitA.shz0_sub psegsAUS m (SP - 65536) 65536 (SP - 32) 8
                        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ).
          eapply (ShadowE1.shz0_agree S6.s6a_segs _ m m1); [exact AGW | | exact S0]. apply SHO; lia.
        - split; [unfold amem_rng; right; unfold HIGHMEM_LO; lia|].
          split; [eapply rng_sub; [exact RLO | lia | lia]|].
          eapply rng_sub; [exact RLS | |]; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
            change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      split; [exact HBS|]. split; [exact HBD|]. reflexivity. }
     
    eapply (implMDA_post_evtW RNG _ s _
              (fun r s' RNG' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
                 zc_postK AI ZC_STACK_Z (zw pcwr) (zw (SP - 32)) gp tp (zw dlc)
                   (zw (dlc / 2 ^ 3 + 2147450880)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m1 (if (ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d)) then wz 12 else errv) lo dst dlen
                   (SP - 32) 0 rcv out dlen' 0 d' s' RNG' ms')).
    { exact (INNER L RNG d s LB LBL FK m1 (zw pcwr) (zw (SP - 32)) gp tp t0 t1 t2 (zw dlc)
               (zw (dlc / 2 ^ 3 + 2147450880)) x15 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo dst
               (SP - 32) src dlen level inb junk errv PREK TT1 DC1 CK1 BUFZ LV). }
    intros [[[rcv out] dlen'] d'] s' RNG' ms' POST. cbv beta iota in POST.
    destruct POST as (FPK & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR'
                      & fc' & m2 & junk' & -> & FRM' & ED2 & TK2 & HA2 & SO2 & AEF2 & MI2 & RT2 & ERR2 & GSH2 & ST2 & SZ2
                      & PR2 & OL2 & OB2 & OUT2 & DLC2 & _ & RCV & DLE & _).
    rewrite RETW. rewrite !USP in ST2, SZ2, PR2.
     
    assert (K2 : forall a, 0 <= a < 2 ^ 64 -> AM.aclient_addr CI LBk (SP - 32) a -> AddrAUS.img_hi <= a ->
                 ~ (dst <= a < dst + dlen) -> ~ (SP - 32 <= a < SP - 32 + 8) ->
                 m2 (Mem.wa a) = m1 (Mem.wa a)
                 /\ (wview psegsAUS m1 (Mem.wa a) <> None -> wview psegsAUS m2 (Mem.wa a) <> None)).
    { intros a Ha HC Hi H1 H2. apply PR2; [exact Ha | exact HC | apply zcXA_out; assumption]. }
    assert (KW2 : forall x : word, SP - 24 <= bv_unsigned x < SP -> m2 x = m1 x).
    { intros x Hx. pose proof (bvu64 x) as Bx.
      destruct (K2 (bv_unsigned x) Bx ltac:(left; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (E & _).
      unfold Mem.wa in E. rewrite MState.Z_to_bv_bv_unsigned in E. exact E. }
     
    assert (DSH : forall a, SHB <= a < HIGHMEM_LO -> ~ (dst <= a < dst + dlen)).
    { destruct HBD as (p & A & n & Hin & H1 & H2).
      assert (Hb : In (to_ablock (p, A, n)) LBk)
        by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hin).
      pose proof (AM.AI_block AI _ _ _ _ _ p A n AH Hb) as (_ & (BK & _) & _).
      intros a Ha Hd. unfold AB.ablk, AB.AIMG_HI, AB.KLS, SHB, HIGHMEM_LO in *. lia. }
    pose proof DWIN as (DAM & _). unfold amem_rng, SHB, HIGHMEM_LO in DAM.
     
    assert (DCL : forall a, dlc <= a < dlc + 8 -> AM.aclient_addr CI LBk (SP - 32) a).
    { intros a Ha. right. right. left. exists (AB.mkABlock (AB.ABFake fc0) FA0 fk0). split; [exact HFKb|]. cbn. dlia_l. }
     
    assert (C0' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m2 (SP - 32) 8 dlen') by exact (ZdDeflRepA.rw8_cellA m2 (SP - 32) dlen' DLC2).
    assert (C8' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m2 (SP - 32 + 8) 8 (bv_unsigned s1)).
    { replace (SP - 32 + 8) with (SP - 24) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C24]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C16' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m2 (SP - 32 + 16) 8 (bv_unsigned s0)).
    { replace (SP - 32 + 16) with (SP - 16) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C16]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (C24' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m2 (SP - 32 + 24) 8 (bv_unsigned ra)).
    { replace (SP - 32 + 24) with (SP - 8) by ring.
      apply (ZcC2TopA1.cell_keep_pw m1 m2); [lia | cbn; lia | | exact C8]. intros x Hx. cbn in Hx. apply KW2. lia. }
    assert (CDS2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m2 (dlc / 2 ^ 3 + 2147450880) 1 0).
    { apply ZcC2TopA0.cell1_0_of_byte; [lia|].
      assert (EX : AsanEmbed.shad dlc = dlc / 2 ^ 3 + 2147450880).
      { unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. lia. }
      destruct (K2 (dlc / 2 ^ 3 + 2147450880) ltac:(lia)
                  ltac:(right; right; right; exists dlc; split; [right; right; exists fc0, FA0, fk0; split;
                                                                [exact HFKb| lia] | symmetry; exact EX])
                  ltac:(lia) ltac:(apply DSH; unfold SHB, HIGHMEM_LO; lia) ltac:(lia)) as (E & _).
      unfold Mem.wa in E. rewrite E.
      assert (E1 : m1 (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))).
      { apply AG1. change (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) with (zw (dlc / 2 ^ 3 + 2147450880)).
        rewrite u_zw_small by lia. lia. }
      rewrite E1. exact SD0. }
    assert (WD2 : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m2 x <> None).
    { intros x Hx. pose proof (bvu64 x) as Bx.
      destruct (K2 (bv_unsigned x) Bx (DCL _ Hx) ltac:(dlia_l) ltac:(dlia_l) ltac:(dlia_l)) as (E & _).
      unfold Mem.wa in E. rewrite MState.Z_to_bv_bv_unsigned in E. rewrite E, AG1 by lia. exact (DMAP x Hx). }
    assert (RS' : rng RNG' (SP - 32) 32)
      by (apply (ZcC2KeepA.rng_fpk_atop L RNG RNG' (SP - 32) 32 FPK ltac:(lia)); eapply rng_sub; [exact RLO | lia | lia]).
    assert (ZD : AFpZone.zapart L dlc 8).
    { apply (AFpZone.zapart_sub L (AB.al_fake L) 11571200); [| dlia_l | dlia_l].
      apply AFpZone.zapart_sclr. exact (AM.AI_fakez AI _ _ _ _ _ AH). }
    assert (RD' : rng RNG' dlc 8) by exact (AFpZone.rng_fpk L RNG RNG' dlc 8 FPK DRNG ZD).
    assert (RDS' : rng RNG' (dlc / 2 ^ 3 + 2147450880) 1).
    { apply (ZcC2KeepA.rng_fpk_fake L RNG RNG' _ 1 FPK); [| | exact RDS];
        unfold AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia. }
    assert (DLN' : 0 <= dlen' < 2 ^ 64) by (pose proof (ZIface.zlength_nonneg out); dlia_l).
     
    refine (EPI _ RNG' m2 FR' fc' gp tp t0' t1' t2' (wz rcv) a1' a2' a3' a4' a5' a6' a7'
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' (SP - 32) dlc dlen' (bv_unsigned ra) (bv_unsigned s0)
              (bv_unsigned s1) ltac:(dlia_l) ltac:(dlia_l) ltac:(Z.div_mod_to_equations; dlia_l) DLCI ltac:(dlia_l) D8
              ltac:(right; dlia_l) DLN' (bvu64 ra) RA2 (bvu64 s0) (bvu64 s1) CDS2 C0' C8' C16' C24' WD2 RS' RD' RDS' _).
    intros m3 a1'' CD3 AG3 G3.
    apply evtF_done. cbv beta iota. unfold CompressClientStmtAU.zc_postA_e.
    split; [exact FPK|].
    exists t0', t1', t2', a1'', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m3, junk'.
    split.
    { replace (SP - 32 + 32) with SP by ring. unfold SP. rewrite !zw_u.
      assert (RP : ret_pc ra = ra).
      { rewrite <- (zw_u ra). unfold zw. apply MState.ret_pc_even; [exact (bvu64 ra) | exact RA2]. }
      rewrite RP. reflexivity. }
    split; [exact FRM'|]. split; [exact ED2|]. split; [exact TK2|].
    assert (AG3' : agree_out [(dlc, 8)] m2 m3).
    { intros x Hx. apply AG3. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (IMGK3 : forall A n, 0 <= A -> A + n <= AddrAUS.img_hi -> disj_franges [(dlc, 8)] A n).
    { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. lia. }
    split.
    { eapply (AM.AI_frame AI L RNG' (psa_m s') _ m2 m3 [(dlc, dlc + 8)] HA2).
      - intros x Hx. cbn [outside] in Hx. apply AG3. lia.
      - exact (ShadowKitA.wmono_grow _ m2 m3 G3).
      - constructor; [| constructor]. cbn [fst snd]. right. left.
        exists (AB.mkABlock (AB.ABFake fc0) FA0 fk0). split; [exact HFKb|]. cbn. lia. }
    split; [exact SO2|].
    split; [exact (aef_cells_agreeW m2 m3 d' _ AEF2 AG3' IMGK3)|].
    split.
    { eapply IbRt6a.mem_inv_agree; [exact AG3' | | exact MI2]. intros x Hx. cbn [in_franges] in Hx. apply WD2. lia. }
    split; [exact (IbRt6a.rt_cellsA_agree _ m2 m3 AG3' (IMGK3 0 AddrAUS.img_hi ltac:(lia) ltac:(lia)) RT2)|].
    split.
    { pose proof ERR2 as HE.
      apply (img_cells_agreeW m2 m3 _ _ _ HE AG3' IMGK3); [vm_compute; discriminate | cbn; vm_compute; discriminate]. }
    split.
    { eapply CompressClientShadowAU.keep_trans; [| eapply CompressClientShadowAU.keep_trans; [exact GSH2|]].
      - apply imgsh_keep_of_wmono. exact (ShadowKitA.wmono_grow _ m m1 G1).
      - apply imgsh_keep_of_wmono. exact (ShadowKitA.wmono_grow _ m2 m3 G3). }
    split.
    { assert (STa : stk psegsAUS m2 lo SP).
      { apply (stk_merge psegsAUS m2 lo (SP - 32) SP ST2); [| lia].
        apply (stk_merge psegsAUS m2 (SP - 32) (SP - 24) SP).
        - pose proof (stk_of_rw_cells psegsAUS m2 _ _ DLC2) as SB.
          match type of SB with stk _ _ _ ?B => replace B with (SP - 24) in SB by (cbn; lia) end. exact SB.
        - pose proof (ZcC2TopA0.stk_growZ m m1 lo SP SP STK G1 ltac:(lia) ltac:(lia)) as SK1.
          destruct (stk_split psegsAUS m1 lo (SP - 24) SP SK1 ltac:(lia)) as (_ & SK1').
          apply (stk_keep_grow m1 m2 (SP - 24) SP SK1' ltac:(lia) ltac:(lia)).
          intros a Ha. apply K2; [dlia_l | left; dlia_l | dlia_l | dlia_l | dlia_l].
        - lia. }
      apply (stk_keep_grow m2 m3 lo SP STa ltac:(lia) ltac:(lia)).
      intros a Ha. split.
      - apply AG3. rewrite Mem.wa_unsigned by dlia_l. lia.
      - intros W. exact (ShadowKitA.wmono_grow _ m2 m3 G3 _ W). }
    split.
    { unfold stk_shz0 in SZ |- *. unfold CompressClientStmtAU.ZC_STACK_A in *.
      apply (ZcC2KeepA.shz0_keep_pw m m3 (SP - 65536) 65536);
        [unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia
        | unfold nshz, shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia
        | | exact SZ].
      intros x Hx. pose proof (bvu64 x) as Bx.
      unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
      rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
      assert (XS : SHB <= bv_unsigned x < HIGHMEM_LO) by (unfold SHB, HIGHMEM_LO; Z.div_mod_to_equations; lia).
      assert (HCx : AM.aclient_addr CI LBk (SP - 32) (bv_unsigned x)).
      { right. right. right. exists (8 * (bv_unsigned x - AsanEmbed.ASHOFF)).
        split; [left; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia|].
        symmetry. apply AM.shad_unshad. }
      destruct (K2 (bv_unsigned x) Bx HCx ltac:(unfold SHB, HIGHMEM_LO in XS; dlia_l) (DSH _ XS)
                  ltac:(unfold SHB, HIGHMEM_LO in XS; dlia_l)) as (E2 & _).
      unfold Mem.wa in E2. rewrite MState.Z_to_bv_bv_unsigned in E2.
      rewrite AG3 by (unfold SHB, HIGHMEM_LO in XS; dlia_l). rewrite E2. apply AG1.
      unfold SHB, HIGHMEM_LO in XS. dlia_l. }
    split.
    { intros a Ha HC NX.
      assert (NS : a < SP - 32 \/ SP <= a).
      { destruct (Z_lt_le_dec a SP) as [L1|L1]; [left | right; exact L1].
        pose proof (client_below_sp AI _ _ _ _ _ SP lo a AH ATL HHI HC L1). lia. }
      assert (NXo : ~ CompressClientStmtAU.zcXA dst dlen (SP - 32) 0 a).
      { intros X. apply NX. unfold CompressClientStmtAU.zcXA in X |- *.
        destruct X as [X|[X|[X|X]]]; [left; exact X | lia | right; right; left; exact X | right; right; right; exact X]. }
      pose proof (PR2 a Ha (ZcC2KeepA.aclient_addr_sp _ _ SP (SP - 32) a ltac:(lia) HC) NXo) as (E2 & W2).
      assert (NXd : ~ (dlc <= a < dlc + 8)) by (intros X; apply NX; unfold CompressClientStmtAU.zcXA; right; left; exact X).
      assert (E1 : m1 (Mem.wa a) = m (Mem.wa a)) by (apply AG1; rewrite Mem.wa_unsigned by dlia_l; dlia_l).
      assert (E3 : m3 (Mem.wa a) = m2 (Mem.wa a)) by (apply AG3; rewrite Mem.wa_unsigned by lia; lia).
      split; [rewrite E3, E2, E1; reflexivity|].
      intros W. apply (ShadowKitA.wmono_grow _ m2 m3 G3). apply W2. exact (ShadowKitA.wmono_grow _ m m1 G1 _ W). }
    split; [exact OL2|]. split; [exact OB2|].
    split.
    { eapply (ShadowKitA.rw_cells_agree psegsAUS _ m2 m3); [exact OUT2| exact AG3'|]. intros x Hx Hin.
      cbn [in_franges] in Hin. cbn [Cells.cells_size Cells.csize] in Hx.
      rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id in Hx by lia. unfold zlength in *. lia. }
    split.
    { apply rw8_of_wrW; [| exact CD3].
      destruct DLC as (_ & WD0). cbn [Cells.cells_size Cells.csize] in WD0.
      apply (wr_at_pwW m m3 dlc 8 WD0). intros x Hx W. pose proof (bvu64 x) as Bx.
      apply (ShadowKitA.wmono_grow _ m2 m3 G3).
      destruct (K2 (bv_unsigned x) Bx (DCL _ Hx) ltac:(dlia_l) ltac:(dlia_l) ltac:(dlia_l)) as (_ & W2).
      unfold Mem.wa in W2. rewrite MState.Z_to_bv_bv_unsigned in W2. apply W2.
      exact (ShadowKitA.wmono_grow _ m m1 G1 _ W). }
    split; [intros C; exfalso; exact (C eq_refl)|].
    split; [exact RCV|]. split; [exact DLE|]. lia.
  Qed.
End Gen.

Section Inst.
  Context {rc : runConstT}.
  Variable AI : AM.AMallocIface.
  Variable RESV : list (Z * Z).

   
  Theorem compress2_of_z : compress2z_stmtA AI RESV -> CompressClientStmtAU.compress2_stmtSAE AI RESV.
  Proof.
    intros INNER. unfold CompressClientStmtAU.compress2_stmtSAE.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src dlen level inb junk errv PRE TT DC CK BUF LV.
    exact (wrap_of_z AI RESV ZcC2EpiA.pcz_c2w ZcC2EpiA.pcz_c2wr (fun w => w) ret_pc_c2wr even_c2wr c2w_top_pro c2w_top_epi INNER
             L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 (wz level) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo dst dlc src dlen level inb junk errv PRE TT DC CK BUF LV eq_refl).
  Qed.

   
  Theorem compress_of_z : compress2z_stmtA AI RESV -> CompressClientStmtAU.compress_stmtSAE AI RESV.
  Proof.
    intros INNER. unfold CompressClientStmtAU.compress_stmtSAE, Deflate.compress_m.
    intros L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
      lo dst dlc src dlen inb junk errv PRE TT DC CK BUF.
    exact (wrap_of_z AI RESV ZcC2EpiA.pcz_cw ZcC2EpiA.pcz_cwr (fun _ => Z_to_bv 64 (-1)) ret_pc_cwr even_cwr cw_top_pro
             cw_top_epi INNER L RNG d s LB LBL FK m ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 FR fc lo dst dlc src dlen ZIface.Z_DEFAULT_COMPRESSION inb junk errv PRE TT DC CK BUF
             ltac:(unfold ZIface.Z_DEFAULT_COMPRESSION; lia) eq_refl).
  Qed.
End Inst.
