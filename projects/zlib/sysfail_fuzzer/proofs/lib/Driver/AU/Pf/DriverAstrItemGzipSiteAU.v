(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGzipAU DriverAstrSerializationFrameAU DriverAstrWriteCallAU DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDriverInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ItemDriverModelAU ItemRecoveryAU ItemEntryAU ItemWriteCallAU ItemInputPostsAU GzipErrorResultAU DriverAstrWriteCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FlushModelAU FlushCallAU FlushEntryAU FlushSlotAU SAU_A49_proof SAU_A49_walk GzipRestoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseDepthA PinnedGzipCloseAU LibRepAP SAU_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A49_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A44_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU LocPin0SAU ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteCallAU GzipPrintShadowAU WriterDirectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module FlushModules.
  Module LibRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
  Module ImplAKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
  Module A_minvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
  Module LibLawsStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
  Module ZdRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
  Module ZiRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
  Module ZtRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
  Module ZtInvU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
  Module PenvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.
  Module LibRepAP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
  Module SAU_s0kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_s0kit.
End FlushModules.
Import FlushModules.

Section Call.
  Context {rc : runConstT}.
  Variable RESV : list (Z*Z).
  #[local] Abbreviation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
  #[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation gd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA.
  #[local] Abbreviation gi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.
  #[local] Abbreviation gr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA.
  Local Notation Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
  Local Notation depth := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemEntryAU.depth.
  Variable compress : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PinnedGzipCloseAU.compress RESV.
  Variable initialize : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PinnedGzipCloseAU.initialize RESV.
  Local Notation block_law := DriverAstrWriteLawsAU.blocks.
  Local Notation slot_law := DriverAstrWriteLawsAU.slot.
  Variable errors:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipErrorResultAU.either_allocation RESV.
  Definition ghcount (g:g44) bs size ni (ov:bool) :=
    ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemDriverModelAU.ghitem g bs (if ov then 4294967297 else size) (if ov then 4294967296 else ni)).
  Theorem run F FB R d0 d s m c sv bs slot e g pv size ni sz na (ov:bool)
    (t0 t1 t2 a4 a5 a6 a7 s10 t3 t4 t5 t6:word) FR fc :
    ctx53 RESV F FB sv -> st53c librep hp AI F FB R d s m c sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A44_io.IO44 F R m bs -> room53 d0 0 d ->
    gzslot53 d c slot g pv -> h_kind e=K_GZ -> e=nthN slot (d_h d) h_empty -> GzBoundS.gz_runU (d_steps d-1) g ->
    rw_cells psegsAUS m (ac_s1 F+88) [C8 (w44 (V_A F))] ->
    0<=size<17 -> ni=(if size=?0 then Z.of_nat(length bs) else Z.of_nat(length bs)/size) ->
    sz=(if ov then 4294967297 else size) -> na=(if ov then 4294967296 else ni) -> Kit m -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (ghcount g bs size ni ov d) s
      (fun res sx Rx msx => let '((r,g'),dx):=res in let dy:=GzSlotUpdatesA.store dx slot g' in
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\ exists fcx mx,
       ret53 F FB (w44 (FB+176)) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemInputPostsAU.wrote45 (w44 r) (w44 ni) (w44 pv) (w44 (Z.b2z ov)) (w44 size) s10 (w44 (V_A F)) fcx mx msx
       /\ frm0 fcx /\ 0<=r<2^64 /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx
       /\ st53c librep hp AI F FB Rx dy sx mx c sv /\ room53 d0 8 dy /\ gzslot53 dy c slot g' pv
       /\ rw_cells psegsAUS mx (ac_s1 F+88) [C8 (w44 (V_A F))]
       /\ sd_h dx (set_nthN slot (d_h dx) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|})=dy)
      (MS (arm_regsSAU F FB (w44 (FB+176)) (w44 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemInputPostsAU.wrote45) (w44 (ac_gp F)) (w44 RATP_A) t0 t1 t2
          (w44 AddrAUS.d_sc_io) (w44 sz) (w44 na) (w44 pv) a4 a5 a6 a7 (w44 ni) (w44 pv) (w44 (Z.b2z ov)) (w44 size) s10 (w44 (V_A F)) t3 t4 t5 t6)
        FR (w44 AddrAUS.f_gzfwrite) fc None m (seg_rom psegsAUS)).
  Proof.
    intros CTX (FP & MC & DF & DK) (BYTES & BY & NMAX) (AR & GR & MF & DI) (PV&SI&HP&PW) HK EE GB CELL SR NEQ SE AE K FC.
    pose proof CTX as (OK & ESP & BK & NS & RSV). pose proof CTX as CTX0.
    set (n:=Z.of_nat(length bs)) in *.
    assert (NZ:0<=n<=32768) by (change (n<=32768) in NMAX;unfold n in *;lia).
    assert (NR:0<=ni<=32768 /\ size*ni<=n).
    { rewrite NEQ. fold n. destruct (Z.eqb_spec size 0) as [->|S0];[lia|].
      pose proof (Z.div_pos n size ltac:(lia) ltac:(lia)).
      pose proof (Z.mul_div_le n size ltac:(lia)).
      assert (n/size<=32768) by (apply Z.div_le_upper_bound;nia). lia. }
    assert (SR0:0<=sz<2^64 /\ 0<=na<2^64 /\ (2^64<=sz*na \/ sz*na<=n)).
    { rewrite SE,AE. destruct ov; [cbn;lia|]. split;[lia|];split;[lia|];right;lia. }
    destruct SR0 as (T0&T1&PROD).
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & err & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HEAP & LR & _).
    assert (GLOB:glob_shzSAU m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto).
    assert (ERR : err=w44 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto). subst err.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_ZTINV_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA gd gi gr _ _ _ _ _ (proj1 LR)) as ZT.
    assert (ER : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv in ZT;tauto).
    assert (SC : GzCallInstSAU.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto).
    pose proof (SysCellsP.sys_cells_wf _ _ _ _ SC) as SW.
    assert (BUD:d_alloc_n d+32<2^31).
    { destruct AR as ((_ & AR & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ MF);unfold ARM_TICKS_MAX in AR;lia. }
    pose proof (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ K)) as PIN.
    assert (RT:GzCallInstSAU.gzc_rt_cellsA m).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto. }
    assert (PE:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA R m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_s0kit.pfx_of_penv R m (proj1 PE) (proj2 PE))) as PREFIX.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipRuntimePinAU.make_pin _ _ _ _ PIN PREFIX (proj2 K)) as RUNTIME.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemEntryAU.pre librep hp AI RESV F FB R d s m c LA LBL _ sv fc CTX0 FP MO block_law DI BUD RT (proj1 PIN) FC) as PRE.
    assert (HG : h_p (nthN slot (d_h d) h_empty)=Some (ZO_gz g)) by exact HP.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A44_write_pre.write_handle44 librep gd gi gr hp AI F FB R d s m c LA LBL _ slot g pv slot_law MO DI (conj PV (conj SI (conj HG PW)))) as HND. pose proof HND as ((REP & RD & WR) & IH).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.gzrepA_boundsA gd gi _ _ _ _ REP) as (_ & _ & RG).
    set (ret := w44 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemInputPostsAU.wrote45).
    pose proof write_scio_range44 as (BP & BE & BH).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemWriteCallAU.call RESV compress initialize errors ret (w44 (ac_s1 F)) (w44 (ac_gp F)) (w44 RATP_A) t0 t1 t2
      (w44 (ac_sp F)) (w44 (ac_s1 F)) (w44 AddrAUS.d_sc_io) (w44 sz) (w44 na) (w44 pv) a4 a5 a6 a7
      (w44 FB) (w44 (shadow_of FB)) (w44 FB) (w44 (FB+176)) (w44 ni) (w44 pv) (w44 (Z.b2z ov)) (w44 size) s10 (w44 (V_A F)) t3 t4 t5 t6
      FR fc m (ac_L F) R s d (ac_lb F++LA) LBL (ac_fk(arm_ctxA F FB)) pv g AddrAUS.d_sc_io sz na bs (ac_lo F) (ac_ab F)
      ltac:(apply unsigned_lit;lia) (proj1 PV) ltac:(apply unsigned_lit;lia) ltac:(apply unsigned_lit;lia) ltac:(apply unsigned_lit;lia)
      ltac:(intros H;lia) HND) as CALL.
    assert (AC:write_aci44 AI) by (unfold write_aci44;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity).
    assert (W:write_rwant44 gr).
    { intros m0 L p gg [INV _] _ _. destruct (GzReadM.gz_rhinv_want gg INV) as [[_ HW] _]. change (2*GzStateS.gz_want gg<=536805376);lia. }
    specialize (CALL ltac:(intros MODE L;split;[exact BP|];split;[exact BYTES|];split;[change (sz*na<=n);lia|];split;[exact BY|];
      split;[apply write_scio_kept44;assumption|];split;[apply DriverAstrWriteCallAU.scio_hull44;lia|];split;[eapply write_scio_asan44;[exact FP|exact GLOB|lia]|];
      intros x XX;exact (write_scio_apart44 AI F FB R (psa_m s) m LA LBL d pv g gd gi HEAP REP x ltac:(unfold n in *;lia)))
      ltac:(intro small; replace AddrAUS.d_sc_io with (AddrAUS.d_sc_io+0) by lia; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipDriverInputAU.staged; [exact HEAP|lia|change (0+sz*na<=32768);lia])
      ltac:(intros WM LEN;pose proof (write_sum44 d g (di_wf d DI) GB);unfold GzBoundS.gz_sum,GzStateS.GZ_OFF_MAX in *;lia)
      (write_want44 gd gi gr _ _ _ _ _ W HND) (proj2 K) PREFIX PIN PRE).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - unfold ghcount. rewrite <-SE,<-AE.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemDriverModelAU.items RESV g bs sz na d slot s R);[exact T0|exact T1|exact PROD|exact NZ|exact BY|
      intro WM;exact (proj1 (proj2 (WR WM)))|exact (proj1 RG)|exact GB|exact DI|exact ER|exact SW|exact HG|exact (proj1 (block_law _ _ _ _ _ LR))|exact BUD|exact CALL].
    - intros [[r g'] dx] sx Rx msx (POST & RF & ZE & SO & TICK & RC & MODE & LOW & GROW & EN).
      destruct POST as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & Fx & fcx & mx & Lx & EQ & PC & BLOCK & KEEP & HND').
      subst msx. pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & iv & ovv & ao & pd1 & pd2 & zr1 & zr2 & SELF & _).
      pose proof (proj1 HND') as HINV.
      assert (RUN:GzBoundS.gz_runU (d_steps dx) g').
      { assert (DS:d_steps dx=d_steps d) by (rewrite ZE;reflexivity). rewrite DS. replace (d_steps d) with (d_steps d-1+1) by lia.
        eapply GzBoundS_proof.gz_runU_step;eauto;pose proof (ArmKitPA.mf_stepsA _ _ _ MF);pose proof (proj1 GR);lia. }
      assert (BUD':0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ DI));lia).
      assert (DP:0<depth /\ depth<=ARM_STACK_A-SAU_DS_FRAME) by (split;[apply Z.ltb_lt|apply Z.leb_le];vm_compute;reflexivity).
      assert (UA:exists junk,rw_cells psegsAUS mx AddrAUS.d_sc_io [CB 0 junk]).
      { exists []. assert (B:0<=AddrAUS.d_sc_io<=2^64) by (split;apply Z.leb_le;vm_compute;reflexivity).
        split;[split;[repeat split|apply Mem.bytes_at_nil;exact B]|].
        change (Mem.wr_at psegsAUS mx AddrAUS.d_sc_io 0). unfold Mem.wr_at;split;[lia|];split;[lia|intros;lia]. }
      pose proof (DriverAstrGzipAU.restore F FB R Rx d dx s sx m mx c LA LBL Lx slot g g' pv depth fcx
        (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g) 8 0 sv OK ESP BK FP NS DF DK MO DI SI ltac:(now rewrite <-EE) HG PW SELF IH RF ZE BUD' SO EN MODE RUN HINV KEEP
        (fun a H=>or_introl H) ltac:(lia) UA (proj1 DP) ltac:(lia)) as REST.
      assert (CP:ltac:(let T:=type of REST in lazymatch T with ?P -> _ => exact P end)).
      { destruct PC as [BODY TAIL];split;[|exact TAIL];
        destruct BODY as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & [NRT EXTRA] & LAST);
        unfold GzCallAU.gz_dpostA;repeat (first [assumption|split]). }
      specialize (REST CP).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.ItemRecoveryAU.held F FB R Rx d dx s sx m mx c LA LBL Lx slot g g' pv depth fcx
        (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g) 8 0 sv (w44 (V_A F)) OK ESP BK FP NS DF DK (proj1 (proj1 (DriverAstrSerializationFrameAU.opened _ _ _ _ _ _ _ _ _ _ _ _) MO)) DI SI ltac:(now rewrite <-EE) HG PW SELF IH RF ZE BUD' SO EN MODE RUN HINV KEEP
        (fun a H=>or_introl H) ltac:(lia) UA (proj1 DP) ltac:(lia) CP CELL) as CELLX.
      destruct REST as (FPX & MCX & DFX & DKX & PRES & DIN & DIX).
      assert (DH:d_h dx=d_h d) by (rewrite ZE;reflexivity).
      assert (STORE:sd_h dx (set_nthN slot (d_h dx) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|})=GzSlotUpdatesA.store dx slot g').
      { unfold GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;now rewrite DH,EE. }
      split;[exact (proj1 (proj1 PC))|]. exists fcx,mx. split.
      { exists ret,q0,q1,q2,b1,b2,b3,b4,b5,b6,b7,q3,q4,q5,q6,Fx.
        assert (RA:ret_pc ret=ret) by (apply bv_eq;vm_compute;reflexivity). now rewrite RA. }
      split;[exact (proj1 (proj2 PC))|]. split;[exact RC|]. split;[exact PRES|].
      split;[exact (conj FPX (conj MCX (conj DFX DKX)))|]. split.
      { split;[exact AR|]. split;[exact GR|]. split;[|exact DIN].
        apply (ArmKitPA.mf_transA 0 8 d0 d _ MF);try lia.
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipRestoreAU.model_frame d dx);[exact ZE|exact TICK|pose proof (vw_cur _ (di_wf _ DI));lia|lia]. }
      split;[|exact (conj CELLX STORE)]. split;[exact PV|]. split;[exact SI|]. split;[|exact PW].
      rewrite (GzSlotUpdatesA.get_stored _ _ _ DIX SI);reflexivity.
  Qed.
End Call.
