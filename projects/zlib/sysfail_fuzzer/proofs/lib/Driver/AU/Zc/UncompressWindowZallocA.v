(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ZLiftSplitA ArmKeepKitSAU ASpKitE0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS HookStateAU ZiRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcAllocA ZcHkStmtIA ZcStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitModelHzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS ZdInitA1 ZdInitHookA1 ZdInitLibZcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitHookZcA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressSig.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressWindowAllocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zsiteSAU.
Local Notation wz x := (Z_to_bv 64 x).
Section HookStep.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (replayD (amallocD RESV) afreeD (T:=DslZlibS.zt) (H:=DslZlibS.zobj)).

  Definition result (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (sp lo items size : Z) (m : mem)
      (errv : word) (r : option (N * (Z -> Z)) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(o, d') := r in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (nb : list (N * (aptrA * Z)))
           (NL : list ablock),
      ms' = MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1
                    (wz (match NL with [blk] => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk | _ => 0 end))
                    a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsAUS)
       
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1))
      /\ match o with
         | None => nb = [] /\ NL = []
         | Some (b, _) => b = Z.to_N (d_alloc_n d)
                          /\ exists p A, nb = [(b, (p, req_zc items size))] /\ NL = [to_ablock (p, A, req_zc items size)]
         end
       
      /\ AHEAPa L RNG' (psa_m s') (NL ++ LB) m' /\ psa_so s' = psa_so s
      /\ (forall blk, In blk NL ->
            (exists body, rw_cells psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk)
                            [CB (Z.to_nat (items * size)) body])
            /\ rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk) (req_zc items size)
            /\ rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr blk))
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (req_zc items size + 7)))
      /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m'
      /\ rw_cells psegsAUS m' RERRNO_A [C4 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then wz 12 else errv)]
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hpresA CI LB sp ZcHkStmtIA.zcXA m m'.

  
  Lemma zalloc : forall (L : alayout)
      (RNG : footprint) (d : DS) (s : PStateA)
      (LH : list ablock) (m : mem) (rr : Z)
      (gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (SP lo items size : Z) (trace : list Z) (errv : word),
    AHEAPa L RNG (psa_m s) LH m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV ->
    ZdInitLibZcA.hook_ciZ CI ->
    mem_inv psegsAUS m -> stk psegsAUS m lo SP -> ATOP + 4096 <= lo -> lo <= SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK -> SP mod 16 = 0 ->
    SP <= al_top L ->

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw m L RNG lo AMALLOC_PC (Z_to_bv 64 SP) s0 (Z_to_bv 64 rr) trace ->
    bv_unsigned s0 <> SP + 8 -> 4096 <= rr < 2 ^ 64 -> rr <> AMALLOC_PC ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    ZdInitLibZcA.aefV m (sd_alloc_n d (d_alloc_n d)) (errv) ->
    0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    0 <= items < 2^32 -> 0 <= size < 2^32 ->
    items * size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX -> 1 <= items * size ->
    rng RNG lo (al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->

    implMDA RNG (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk => zalloc hk items size) d) s
      (result (wz rr) gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d s LH SP lo items size m errv)
      (MS (mkR (Z_to_bv 64 rr) (Z_to_bv 64 SP) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items)
               (Z_to_bv 64 size) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ZcAllocA.A_ZCALLOC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG d s LH m rr gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc SP lo items size trace errv
      HEAP RES CI0 MI ST LO DEPTH ALIGN TOP UNW NONADJ RETURN SITE RT AE SCH TICK CFG
      ITEMS SIZE MAXREQ POS STACK IMG.
    set (t := d_alloc_n d) in *.
    set (bit := aef_bit (d_sched32 d) (sched_ext (d_cfg d)) t).
    set (ev := ZdInitModelHzU.zev_of_r req_zc bit t items size).
    set (answer := if bit then None else Some (Z.to_N t, G0 t)).
    set (ghost := mkG (DslBytes.m32 (t + 1)) (d_sched32 d) (d_cfg d) [ev]).
    assert (RUN : zalloc (hooksD req_zc G0) items size
                   (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (answer, ghost)).
    { unfold answer, ghost, ev, ZdInitModelHzU.zev_of_r. cbn [hooksD zalloc zg_tick zg_cfg zg_sched32 zg_log]. fold t bit.
      destruct bit; reflexivity. }
    apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_zc G0
      (fun hk => zalloc hk items size) d answer ghost RNG s _ _ RUN)).
    cbn [ghost zg_log rev app].
    eapply (UncompressWindowAllocA.allocate AI RESV t errv [] L RNG d s LH m rr
      gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 F fc SP lo items size trace [] _ _ [] []);
      try assumption; try exact (Forall_nil _).
    intros og st rng' m' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
      OUT LE HP SO BODY RANGES [AE' ERR'] MI' ST' RT' PRES _ _.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.implMDA_modify_ret. apply evtF_done.
    unfold result. cbv beta iota zeta. split; [exact LE|].
    exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m'.
    exists (ZdInitLibZcA.onbA og t (items * size)), (map to_ablock (ZdInitLibZcA.onlA og (items * size))).
    assert (REQ : req_zc items size = items * size).
    { apply ZcAllocA.zc_req_A; [exact ITEMS|exact SIZE|unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX in MAXREQ; lia]. }
    fold bit in OUT. unfold answer. fold t bit. rewrite <- OUT. rewrite REQ.
    destruct og as [[[p addr] bytes]|]; cbn [ZdInitLibZcA.isnoneA] in *.
    all: split; [reflexivity|]. all: split; [reflexivity|].
    - split; [split; [reflexivity| exists p, addr; split; reflexivity]|].
      split; [exact HP|]. split; [exact SO|]. split.
      + intros blk [<-|[]]. split; [exists bytes; exact (proj1 BODY)|].
        exact (RANGES p addr bytes eq_refl).
      + exact (conj AE' (conj MI' (conj ST' (conj RT' (conj ERR' PRES))))).
    - split; [split; reflexivity|]. split; [exact HP|]. split; [exact SO|].
      split; [intros blk []|].
      exact (conj AE' (conj MI' (conj ST' (conj RT' (conj ERR' PRES))))).
  Qed.
End HookStep.
