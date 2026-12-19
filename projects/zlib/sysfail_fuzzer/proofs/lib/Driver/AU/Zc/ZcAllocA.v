(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Binders Ports Premises Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Allocator Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_tmallocF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.

 
Definition A_ZCALLOC : Z := AddrAUS.f_zcalloc.

 
 
 
Section ZcAllocA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  

  Definition zc_zalloc_hookA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DSA) (s : PStateA) (LB : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (sp lo items size : Z) (tr : list Z),
      AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV -> tmalloc_ciA CI ->
      mem_inv psegsAUS m -> stk psegsAUS m lo sp -> ATOP + 4096 <= lo -> lo <= sp - TMALLOC_STACK_A -> sp mod 16 = 0 ->
      sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aunw m L RNG lo
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC (Z_to_bv 64 sp) s0 ra tr ->
      bv_unsigned s0 <> sp + 8 -> 4096 <= bv_unsigned ra ->
      bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
       
      aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsAUS m tm_errno [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
       
      0 <= items < 2^32 -> 0 <= size < 2^32 -> 1 <= items * size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX ->
       
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      rng RNG tm_errno 4 ->
      implMDA RNG (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size) d) s
        (tramp_malloc_postA AI ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d s LB sp lo (req_zc items size) m)
        (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size)
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_ZCALLOC) fc None m (seg_rom psegsAUS)).
End ZcAllocA.

 
 
 
 
Lemma zc_req_A : forall items size, 0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size < 2^32 ->
  req_zc items size = items * size.
Proof.
  intros items size HI HS HN. unfold req_zc, ZIface.mul32, ZIface.wrap32.
  first [ (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; nia)
        | (rewrite Z.land_ones by lia; apply Z.mod_small; nia) ].
Qed.

Section ZcAllocAProof.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).

   
  Local Lemma zc_prefix : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
    evtF psegsAUS RNG (fun ms' => implMDA RNG c s Q ms') ms -> implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. unfold implMDA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.implF_evtF; [exact H|]. intros ms' H'; exact H'.
  Qed.

  Theorem allocation_machine : zc_zalloc_hookA AI RESV.
  Proof.
    unfold zc_zalloc_hookA.
    intros L RNG d s LB m ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
      sp lo items size tr HA RV CIH MI ST LOA LOS SP16 STOP UNW S0N RA4 RAN RT AEF ERR SCH AN CFG HI HS HN
      FSTK FIMG FERR.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX in HN.
    assert (RQ : req_zc items size = items * size) by (apply zc_req_A; lia).
     
    change (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) items size) d)
      with (ZHooksS.zliftS (amallocD RESV) afreeD ZHooksD.G0 (fun hk => ZHooksS.gh_malloc hk (req_zc items size)) d).
     
    apply zc_prefix.
    unfold A_ZCALLOC.
    zstep. zstep. zstep. zstep.
    apply evtF_done.
    match goal with |- context [Z.land (size * items) ?K] =>
      replace (Z.land (size * items) K) with (req_zc items size)
        by (unfold req_zc, ZIface.mul32, ZIface.wrap32; rewrite Z.mul_comm; reflexivity) end.
    match goal with |- implMDA _ _ _ _ (MS ?R ?FR ?PC ?FC ?X ?MM ?RO) =>
      change PC with (Z_to_bv 64 A_TRAMP_MALLOC) end.
    eapply (A_tmallocF.tramp_mallocA_ok AI RESV L RNG d s LB m ra gp t0 t1 t2 s0 s1 _ _ a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc sp lo (req_zc items size) tr).
    all: first [ exact HA | exact RV | exact CIH | exact MI | exact ST | exact LOA | exact LOS | exact SP16 | exact STOP
               | exact UNW | exact S0N | exact RA4 | exact RAN | exact RT | exact AEF | exact ERR | exact SCH | exact AN
               | exact CFG | exact FSTK | exact FIMG | exact FERR
               | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AREQMAX; rewrite RQ; lia) ].
  Qed.

  #[local] Abbreviation caller := (@Allocator.Shadow.site alayout ablock).
  Definition allocation_valid (t : caller) : Prop.
  Proof.
    let ty := Allocator.Shadow.signature_at (zc_zalloc_hookA AI RESV) t in Binders.read_pre ty.
  Defined.
  Definition allocation_start (t : caller) : machine_state.
  Proof.
    let ty := Allocator.Shadow.signature_at (zc_zalloc_hookA AI RESV) t in GzipShadow.read_start ty.
  Defined.
  Definition allocation_post (t : caller) (out : Allocator.Shadow.result) : Prop.
  Proof.
    let ty := Allocator.Shadow.signature_at (zc_zalloc_hookA AI RESV) t in GzipShadow.read_post ty out.
  Defined.

  Definition allocation_layout : Allocator.Spec.layout.
  Proof.
    refine (Allocator.Spec.bind
      (GzipShadow.image psegsAUS AProto.fstepS RESV
        Allocator.Shadow.world Allocator.Shadow.range Allocator.Shadow.process allocation_start
        (fun t => Leaf.mem (Allocator.Shadow.r t)) (fun _ => Allocator.Shadow.select)
        Allocator.Shadow.input
        (fun t => AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
          (Allocator.Shadow.blocks t) (Allocator.Shadow.stack t))
        (fun _ => tm_XA) allocation_valid allocation_post
        ltac:(Allocator.Shadow.frame A_hookStmt.hpresA))
      psegsAUS PAEF_BLOCK _ _).
    - Allocator.Shadow.supply allocation_valid.
    - Allocator.Shadow.recover.
  Defined.

  Theorem allocation_contract : Allocator.Spec.contract allocation_layout.
  Proof.
    apply Ports.lift. intros t V. pose proof allocation_machine as Run.
    hnf in Run. Premises.apply_premises Run V.
  Qed.

  Theorem zc_zalloc_hookA_ok : zc_zalloc_hookA AI RESV.
  Proof.
    intros until tr.
    Allocator.Shadow.invoke allocation_contract alayout ablock L RNG d s LB sp lo items size tr.
  Qed.
End ZcAllocAProof.
