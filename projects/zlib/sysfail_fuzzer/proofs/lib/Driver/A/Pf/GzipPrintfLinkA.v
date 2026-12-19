(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Frame PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Resource Source Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Site.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA GzCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfPhasesA GzipPrintfHeadFrameA GzipPrintfHeadEntryA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
Module E := GzipPrintfHeadFrameA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation lifted resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Import Site.ShadowSite.
Local Open Scope Z_scope.
Section Link.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Definition native := forall
  ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn,
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  let post := GzipPrintfHeadEntryA.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  ImplA.implMDA R (lifted resv (fun hk=>GzPrintf_m.gzvprintf_x hk g (concat ps) r) d) st
    (fun res s R ms=>post res s R ms /\ GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA (ms_mem ms) tp)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAS.f_gzvprintf) fc None m (seg_rom psegsAS)).

#[local] Abbreviation caller := (@entry OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock).
Ltac statement_at t := let ty := packed_at native t in eval cbv zeta in ty.

Definition pre (t : caller) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.

Definition post (t : caller) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipShadow.read_post ty out. Defined.

Definition initial (t : caller) : machine_state.
Proof. let ty := statement_at t in GzipShadow.read_start ty. Defined.

Definition abi : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DASImg.psegsAS AProto.fstepS
    resv world range process initial (fun t => mem (r t))
    (fun _ (p : program) => p) (fun t => render (stream t) (text t) (parts t) (size t))
    Asan.state_bytes Asan.changes pre post _).
  intros t [[[[[value g] d] st] rng] ms] H.
  destruct H as [H _]. keep_stream GzWriteSA.gz_ahandleA GzCallA.gz_call_postA H ms.
Defined.

Definition image : layout.
Proof.
  refine (Source.bind format_text needed abi needed (fun _ h => h)
    (0 :: nil) address (fun _ => Resource.direct (seg_rom DASImg.psegsAS)) _).
  intro t. Source.expose pre t. unfold E.pre, GzVprintfPhasesA.gzv_preA.
  Source.cstring DASImg.psegsAS (mem (r t)) (address t) (text t)
    True.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  hnf in Run.
  apply_premises Run Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps len canary.
  cbv zeta.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ H (@here OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock AL RNG rs st d LB LBL FK p g lo B A VA fmt slots args ps len canary) facts))).
Qed.
End Link.
