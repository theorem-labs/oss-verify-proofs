(** * ZL2W.RtDeflJKA — the AX deflate bridge (route (V)),               ,              NEW.  Built up
      piece by piece; every piece is a closed lemma (no Admitted).  Started by                         from
      the K r2 reduction draft header (ZzDeflRed3). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4d14 RtDeflate14.   (* [14] as RtMSpecA / M0J.DRebase64 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import GzCallJ RtM2ZDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtEnvAXLawsJK RtEnvAXLawsJK2 RtShome RtGlueJ RtM2ZDefsJK
  RtM0DRepA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (        applier): winner W5AR/A/ZG_dioG.v *)
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)

Section DeflBridge.
Context {CE__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Ceiling.Ceiling} {AR__ : RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable rt_slot5 : rts RT -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts RT -> Z -> Z.
Variable rt_allowB : rts RT -> Prop.
Local Notation ARTr := (ART RT).
Local Notation livr := (rt_live RT).
Local Notation frr := (rt_frames RT).
Local Notation sp0r := (rt_sp0 RT).
Local Notation ceilr := (rt_ceil RT).
Local Notation St := Prog.PState.
Local Notation env := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glkF := (RtEnvAXLawsJK2.glk2 (St := St) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
                          rt_allowB).
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (RtMSpecA.rzc_specA cu u2win).
Variable zstk : rt_zcallee -> Z.
Variable cost_df : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr * Z) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr -> Z -> zDS z -> Z -> Z -> Z -> Z -> Z ->
                   list Z -> list byte -> list byte -> Z.

(** the donor: the moved DAA_Stmt4.deflate_in_cpsG4, V image (open obligation MOVERG4) *)
Hypothesis DONOR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.G.DAA_Stmt4.deflate_in_cpsG4 RT.
(** MR's predicate in the V class (at AX, MR := MRS: JInstSG.MRS_vcl), and closed under materialization *)
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable MR RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.

(** ** 1. ACT: the deflate call's model act at AX is a pure return of rt_dcall *)
Definition dcall_aval (ds : zDS z) (din : list Z) (room fl : Z) : (Z * zDS z * Z * list Z)%type :=
  (* [14] zlib 1.4 (              ): the 1.4 call, as RtMSpecA.rzc_specA (        ) and M0J.DRebase64.dm0w_call64 *)
  let '(rc, s', used, outb) := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate (snd ds) din room fl in (rc, (fst ds, s'), used, outb).

Lemma act_dcall : forall (ds : zDS z) (din : list Z) (room fl : Z) (s : St),
  zc_dcall z ds din room fl s = ITree.Ret (ITree.Exc.Ok (dcall_aval ds din room fl, s)).
Proof.
  intros ds din room fl s. unfold dcall_aval, RtMSpecA.rzc_specA. cbn [zc_dcall].
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate (snd ds) din room fl) as [[[rc s'] used] outb]. reflexivity.
Qed.

(** ** 2. SRC: a donor whose post is ZA_env's dpostA, in the shape RtGlueJ.glueJ_ret takes.  [DPRE] is the donor's
    conclusion at one entry state for every predicate of the V class; [SPREd] / [POSTMSd] pack its arguments
    existentially, so the bridge BPRE only has to produce DPRE (by applying the donor) and BPOST reads the post. *)
Definition DPRE (Σ : rts RT) (ms : machine_state) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (W : list (Z * Z)) (cost : Z) (m : mem) (K : word -> mem -> Prop) : Prop :=
  forall PMc, vmgrow_stable PMc -> mat_stable PMc ->
    cps RtImageA.rta_psegs (ASTA RT Σ PMc (eq ms))
      (W5A.A.ZA_env.dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W cost m K).

Definition SPREd (Σ : rts RT) (ms : machine_state) : Prop :=
  exists (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (W : list (Z * Z)) (cost : Z) (m : mem)
         (K : word -> mem -> Prop),
    DPRE Σ ms ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W cost m K.

Definition POSTMSd (Σ : rts RT) (ms : machine_state) (Σ' : rts RT) (ms' : machine_state) : Prop :=
  exists (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (W : list (Z * Z)) (cost : Z) (m : mem)
         (K : word -> mem -> Prop),
    DPRE Σ ms ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W cost m K
    /\ (exists (v : word) (m' : mem), W5A.A.RetF.ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms'
          /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) W m m'
          /\ K v m')
    /\ W5A.A.Zlib_iface.za_same RT Σ Σ' cost.

Lemma src_dpostA : forall (Σ : rts RT) (PMc : Model -> Prop) (ms : machine_state),
  vmgrow_stable PMc -> mat_stable PMc -> SPREd Σ ms ->
  cps RtImageA.rta_psegs (ASTA RT Σ PMc (eq ms)) (fun c => exists Σ' : rts RT, ASTA RT Σ' PMc (POSTMSd Σ ms Σ') c).
Proof.
  intros Σ PMc ms HV HM (ra & sp & gp & tp & s0 & s1 & s2 & s3 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & lo & W & cost
                         & m & K & HD).
  eapply cps_conseq; [exact (HD PMc HV HM)| intros c Hc; exact Hc|].
  intros c (Σ' & HA & HZ). exists Σ'.
  eapply AST_conseq; [exact HA| | intros mo Hmo; exact Hmo].
  intros ms' Hms'. exists ra, sp, gp, tp, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, lo, W, cost, m, K.
  split; [exact HD|]. split; [exact Hms'| exact HZ].
Qed.

End DeflBridge.
