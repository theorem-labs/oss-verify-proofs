(* place_at: the hint-0 grant at P is the placement rule's answer at a model of the class PMc that has the runtime
   state's maps.  It names no configuration, so it passes every cps step next to sgrant_ok.  grant_nodeVP is
   grant_nodeV whose post also carries place_at. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_sys_stmt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.

Definition place_at (PMc : Model -> Prop) (Σ : rtsA) (P len : Z) : Prop :=
  exists mo, PMc mo /\ ARTM_A Σ mo
    /\ LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo))
         (Z_to_bv 64 0) len (Z_to_bv 64 P) = true.

Lemma place_at_intro : forall (Σ : rtsA) (PMc : Model -> Prop) (mo : Model) (len : Z) (a : word),
  PMc mo -> ARTM_A Σ mo ->
  LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mo) (kb_thp (m_kernel mo))
    (Z_to_bv 64 0) len a = true ->
  place_at PMc Σ (bv_unsigned a) len.
Proof.
  intros Σ PMc mo len a H1 H2 H3. exists mo. split; [exact H1|]. split; [exact H2|].
  rewrite Z_to_bv_bv_unsigned. exact H3.
Qed.

Definition grant_nodeVP : Prop :=
  forall (Σ : rtsA) (Σ' : Z -> rtsA) (PMc : Model -> Prop) (Pm : machine_state -> Prop) (K : Z -> machine_state -> Prop) (len : Z),
  vmgrow_stable PMc -> mat_stable PMc -> rt_wf Σ ->
  0 < len -> len mod 4096 = 0 -> len <= 2 ^ 32 -> A_bytes (aw Σ) + rt_eager Σ + len <= EAGER_MAX ->
  (forall P, lay (Σ' P) = lay Σ /\ aw (Σ' P) = aw Σ /\ Permutation (rt_maps (Σ' P)) ((Z_to_bv 64 P, Z_to_bv 64 len) :: rt_maps Σ)
     /\ rt_eager Σ + len <= rt_eager (Σ' P) /\ A_bytes (aw Σ) + rt_eager (Σ' P) <= EAGER_MAX) ->
  (forall ms, Pm ms -> ms_svc_pending ms = Some (Z_to_bv 64 222) /\ areg ms 10 = Z_to_bv 64 0 /\ areg ms 11 = Z_to_bv 64 len
      /\ areg ms 12 = Z_to_bv 64 3 /\ areg ms 13 = Z_to_bv 64 34 /\ areg ms 15 = Z_to_bv 64 0
      /\ forall P, sgrant_ok Σ P len -> K P (nretA ms (mkEffect (Z_to_bv 64 P) [] [(Z_to_bv 64 P, Z_to_bv 64 len)]))) ->
  cps asegs (ASTA RTA Σ PMc Pm)
    (fun c => exists P, sgrant_ok Σ P len /\ place_at PMc Σ P len /\ ASTA RTA (Σ' P) PMc (K P) c).
