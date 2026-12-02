(** * W5D.MallocJA — the MALLC slot (      's A5InstA: [malloc_coreJ nstep_ok nexit mem_node MRS RT ps_so a_malloc_k])
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      at a layout-guarded RTB with the driver constants, [RTB_LD L] (            ,           ;           "then the J
      wrapper").  NEW.
    By ImplJAProofs.J_path:
    - the machine part is [rtbLD_mallocV]: the A side's V contract (RT_malloc.malloc_contractV, at MALLOC_NMAX = 2^30)
      lifted to RTB_LD L at PMc := vm_grow mo0, keeping the allocation class (the F2 tail);
    - the model's malloc is silent ([mj_silent] from RtMSpecAProgFree.mtree_malloc_k);
    - the model path from any [mm] with [MRS mm mo0]:
      * primary (n <= 64512): the refill picks no map, the user pick is p/16 - 1 ([mj_prim]); MRS is kept
        (RT_mallocJcore.malloc_mrs_prim, the machine's own fixed maps are inside MRS);
      * secondary: lps's fresh read-write grant arm at the machine's chunk P ([mj_grant_step], by
        RtMSpecANRa.grant_eq), decoded by dec_mmap only below alloc_ceiling ([mj_dec]), then no chunk-table map, then
        P + A_UOFF ([mj_sec]); MRS of the model after the grant is RT_mallocJcore.malloc_mrs_sec.
    The ceiling: dec_mmap accepts a grant only below alloc_ceiling, and the machine's grant is bounded by l_ACEIL
    (= lps's alloc_top), so the layout predicate must give [l_ACEIL l <= alloc_ceiling] ([LC] below;             
           note:       's RtbArA lay_link carries it at r3).  The AsanRes link is not needed: the model path takes
    no MAP_FIXED map. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Mm Require Import Mmap.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.
Require LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.   (*         (   ): mj_grant_step's placement premise *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA Arr Mem Cells Frame Exec RzCPS MState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.R_sizeclass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_fs_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_fsbmiss.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_malloc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_mallocJcore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_B.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_rec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RTB_carry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AB.RT_MRSgrant.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtPairSim RtPairA RtPairMem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_placeP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.JInstSPA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJPlace.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RNRa := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa expanded *)
(* kitfix4 alias stage: Module RPF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation St := Prog.PState.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** ** 1. the machine part: malloc's V contract at RTB_LD L, the allocation class kept *)

Section VLift.
Hypothesis MV : malloc_contractV.

Theorem rtbLD_mallocV : forall (L : layoutA -> Prop) (S : rtsA) (g : fsst) PMc
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= MALLOC_NMAX -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fa550 ->
  Z.of_nat (length (live S)) < LIVE_MAX -> mcost n <= credit S ->
  ART (RTB_LD L) (S, g) m -> mem_inv asegs m -> call_ok RTA S m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA (RTB_LD L) (S, g) PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                                     s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m)))
    (fun c => exists (S' : rtsA) (p : Z),
       ASTA (RTB_LD L) (S', g) PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
            /\ rt_after (RTB_LD L) (S', g) (bv_unsigned sp) lo m m'
            /\ rt_pres (live_B (S, g)) (frames_B (S, g)) (bv_unsigned sp) m m'
            /\ wr_at asegs m' p n /\ acc asegs m' p n) c
       /\ live S' = (p, n) :: live S /\ lay S' = lay S /\ credit S' = credit S - mcost n
       /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
       /\ (n <= 64512 \/ exists P, p = P + 6144 /\ grant_ok (lay S) P (smsz n)
             /\ Forall (fun e => apart P (smsz n) (bv_unsigned (fst e)) (bv_unsigned (snd e))) (rt_maps S)
             /\ In (Z_to_bv 64 P, Z_to_bv 64 (smsz n)) (rt_maps S'))).
Proof.
  intros L S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    VGS MST Hn Ha0 Htp Hlen Hcr (HB & HL & HD) MI CALL UW.
  pose proof HB as (HA & FR & _).
  eapply cps_conseq.
  { exact (MV S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
             VGS MST Hn Ha0 Htp Hlen Hcr HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & p & HAS & Hlive & Hfr & _ & _ & Hcr' & Hp0 & Hpm & Hpn & TL & EL).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr'. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr'.
  assert (FR' : frames S' = []) by (rewrite Hfr; exact FR).
  exists S', p.
  split; [|split; [exact Hlive|split; [exact EL|split; [exact Hcr'|split; [exact Hp0|split; [exact Hpm|split; [exact Hpn| exact TL]]]]]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HA' & MI' & WM & STK) & PRES & WR & ACC & (W & MU & FM)).
  exists m'. split; [exact RET|]. split; [|split; [|split; [exact WR| exact ACC]]].
  - split; [|exact (conj MI' (conj WM STK))].
    split; [exact (rtb_carry_w S S' g m m' W HB HA' FR' EL MU WM FM)|].
    split; [cbn [fst] in HL |- *; rewrite EL; exact HL| exact (fsb_drv_keep W m m' MU (proj2 FM) HD)].
  - exact (rtb_pres S g m m' W (bv_unsigned sp) HB MU (fsb_miss_box _ _ FM) PRES).
Qed.
End VLift.

(** the same lift over malloc_contractVP: the post keeps malloc_postVP's runtime-map facts (primary: the maps are
    unchanged; secondary: place_at of the grant and every map after the call is the new chunk or an old one) *)
Section VLiftP.
Hypothesis MVP : malloc_contractVP.

Theorem rtbLD_mallocVP : forall (L : layoutA -> Prop) (S : rtsA) (g : fsst) PMc
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (n lo : Z),
  vmgrow_stable PMc -> mat_stable PMc ->
  1 <= n <= MALLOC_NMAX -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 0x5fa550 ->
  Z.of_nat (length (live S)) < LIVE_MAX -> mcost n <= credit S ->
  ART (RTB_LD L) (S, g) m -> mem_inv asegs m -> call_ok RTA S m sp lo -> unwind_ch m ra s0 sp ->
  cps asegs (ASTA (RTB_LD L) (S, g) PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                                     s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m)))
    (fun c => exists (S' : rtsA) (p : Z),
       ASTA (RTB_LD L) (S', g) PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms
            /\ rt_after (RTB_LD L) (S', g) (bv_unsigned sp) lo m m'
            /\ rt_pres (live_B (S, g)) (frames_B (S, g)) (bv_unsigned sp) m m'
            /\ wr_at asegs m' p n /\ acc asegs m' p n) c
       /\ live S' = (p, n) :: live S /\ lay S' = lay S /\ credit S' = credit S - mcost n
       /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
       /\ ((n <= 64512 /\ rt_maps S' = rt_maps S) \/ exists P, 64512 < n /\ p = P + 6144 /\ grant_ok (lay S) P (smsz n)
             /\ Forall (fun e => apart P (smsz n) (bv_unsigned (fst e)) (bv_unsigned (snd e))) (rt_maps S)
             /\ In (Z_to_bv 64 P, Z_to_bv 64 (smsz n)) (rt_maps S')
             /\ place_at PMc S P (smsz n)
             /\ incl (rt_maps S') ((Z_to_bv 64 P, Z_to_bv 64 (smsz n)) :: rt_maps S))).
Proof using MVP.
  intros L S g PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
    VGS MST Hn Ha0 Htp Hlen Hcr (HB & HL & HD) MI CALL UW.
  pose proof HB as (HA & FR & _).
  eapply cps_conseq.
  { exact (MVP S PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n lo
             VGS MST Hn Ha0 Htp Hlen Hcr HA MI CALL UW). }
  { intros c Hc. exact Hc. }
  intros c (S' & p & HAS & Hlive & Hfr & _ & _ & Hcr' & Hp0 & Hpm & Hpn & TL & EL).
  cbn [rt_live rt_frames rt_credit RTA] in Hlive, Hfr, Hcr'. unfold rtA_live, rtA_frames, rtA_credit in Hlive, Hfr, Hcr'.
  assert (FR' : frames S' = []) by (rewrite Hfr; exact FR).
  exists S', p.
  split; [|split; [exact Hlive|split; [exact EL|split; [exact Hcr'|split; [exact Hp0|split; [exact Hpm|split; [exact Hpn| exact TL]]]]]]].
  unfold ASTA in HAS |- *. eapply AST_conseq; [exact HAS| |intros mo Hmo; exact Hmo].
  intros ms (m' & RET & (HA' & MI' & WM & STK) & PRES & WR & ACC & (W & MU & FM)).
  exists m'. split; [exact RET|]. split; [|split; [|split; [exact WR| exact ACC]]].
  - split; [|exact (conj MI' (conj WM STK))].
    split; [exact (rtb_carry_w S S' g m m' W HB HA' FR' EL MU WM FM)|].
    split; [cbn [fst] in HL |- *; rewrite EL; exact HL| exact (fsb_drv_keep W m m' MU (proj2 FM) HD)].
  - exact (rtb_pres S g m m' W (bv_unsigned sp) HB MU (fsb_miss_box _ _ FM) PRES).
Qed.
End VLiftP.

(** ** 2. the model side *)

Lemma mj_vg_refl : forall mo, vm_grow mo mo.
Proof.
  intros mo. split.
  - repeat split.
  - split; [split|].
    + exists []. split; [reflexivity| intros e []].
    + intros e _. lia.
    + exact (vm_shkeep_refl mo).
Qed.

(** a tree of memory requests is silent at every model *)
Lemma mj_silent : forall {R} (t : itree node R) mo, memtree t -> silent_tree nstep_ok mem_node t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo H; cbn [memtree silent_tree] in *.
  - exact I.
  - destruct H as [Hn Hk]. split; [exact Hn|]. intros rsp mo' evs _. exact (IH rsp mo' (Hk rsp)).
  - intros bs. exact (IH bs mo (H bs)).
Qed.

(** RtMSpecALeaf's three path intro forms, at St *)
Lemma mj_bind : forall {A B} (m : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St A) (k : A -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St B) s mo a s1 mo1 r mo2,
  tpath nstep_ok (m s) mo [] (Ok (a, s1)) mo1 -> tpath nstep_ok (k a s1) mo1 [] r mo2 ->
  tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind m k s) mo [] r mo2.
Proof.
  intros A B m k s mo a s1 mo1 r mo2 H1 H2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind. apply tpath_ebind. right.
  exists [], (a, s1), mo1, []. split; [exact H1|]. split; [exact H2| reflexivity].
Qed.

Lemma mj_pick : forall (n : Z) s mo bs, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.fit n bs = bs -> tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mpick St n s) mo [] (Ok (bs, s)) mo.
Proof. intros n s mo bs E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mpick. cbn [tpath]. exists bs. rewrite E. repeat split. Qed.

Lemma mj_ret : forall {A} (a : A) (s : St) mo, tpath nstep_ok (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret St A a s) mo [] (Ok (a, s)) mo.
Proof. intros A a s mo. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret. cbn [tpath]. repeat split. Qed.

Lemma mj_smsz_al : forall n, smsz n mod 4096 = 0.
Proof.
  intros n. unfold smsz, pg_up. set (q := (needed n + rz_size n + 4095) / 4096).
  replace (q * 4096 + 4096) with ((q + 1) * 4096) by ring. apply Z.mod_mul. lia.
Qed.

(** a secondary chunk's size is far below 2^62 (jc_smsz_ge's computation, the other way; no RT_dsec in the cone) *)
Lemma mj_smsz_lt : forall n, 64512 < n <= 2 ^ 30 -> smsz n < 2 ^ 62.
Proof.
  intros n Hn. unfold smsz, needed, rz_size, rz_log, rounded, pg_up.
  repeat match goal with |- context [n <=? ?c] => destruct (Z.leb_spec n c); [lia|] end.
  rewrite (Z.max_l n 1) by lia. rewrite (Z.max_l n 8) by lia.
  change (16 * 2 ^ 7) with 2048.
  pose proof (Z.div_mod (n + 7) 8 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (n + 7) 8 ltac:(lia)) as M1.
  remember ((n + 7) / 8) as q eqn:Eq. remember ((n + 7) mod 8) as r eqn:Er.
  pose proof (Z.div_mod (8 * q + 2048 + 2048 + 4095) 4096 ltac:(lia)) as D2.
  pose proof (Z.mod_pos_bound (8 * q + 2048 + 2048 + 4095) 4096 ltac:(lia)) as M2.
  remember ((8 * q + 2048 + 2048 + 4095) / 4096) as q2 eqn:Eq2.
  remember ((8 * q + 2048 + 2048 + 4095) mod 4096) as r2 eqn:Er2.
  clear Eq Er Eq2 Er2. lia.
Qed.

Lemma mj_pru : forall z, z mod 4096 = 0 -> page_round_up_Z z = z.
Proof.
  intros z Hz. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.pru_ge z) as H1. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.pru_le_al z z Hz (Z.le_refl z)) as H2. lia.
Qed.

Section Model.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.

(** primary: no refill map, then the user pick p/16 - 1 *)
Lemma mj_prim : forall n p (s : St) mm, 1 <= n <= 64512 -> 0 < p -> p mod 16 = 0 -> p < 2 ^ 47 ->
  tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k n s) mm [] (Ok (p, s)) mm.
Proof.
  intros n p s mm Hn Hp0 Hpm Hpt.
  assert (FP : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_from_primary n = true).
  { change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_from_primary n) with (from_primary n). apply (from_primary_iff n ltac:(lia)). lia. }
  assert (EU : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_fit_user (p / 16 - 1) = p).
  { pose proof (Z.div_mod p 16 ltac:(lia)) as D. rewrite Hpm in D.
    assert (Q1 : 1 <= p / 16) by lia.
    assert (Q2 : p / 16 < 2 ^ 43) by (apply Z.div_lt_upper_bound; lia).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_fit_user. rewrite Z.mod_small by lia. lia. }
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k. rewrite FP.
  apply mj_bind with (a := tt) (s1 := s) (mo1 := mm).
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_refill.
    apply mj_bind with (a := [0; 0; 0; 0; 0]) (s1 := s) (mo1 := mm); [apply mj_pick; reflexivity|].
    cbv beta. cbn [nth]. change (Z.odd 0) with false. change (Z.odd (0 / 2)) with false. cbv iota.
    apply mj_bind with (a := tt) (s1 := s) (mo1 := mm); [apply mj_ret|]. cbv beta. apply mj_ret.
  - cbv beta. apply mj_bind with (a := [p / 16 - 1]) (s1 := s) (mo1 := mm); [apply mj_pick; reflexivity|].
    cbv beta. cbn [hd]. rewrite EU. apply mj_ret.
Qed.

(** lps's fresh read-write grant arm at P, under A4's granted relation *)
Lemma mj_grant_step : forall (mm : Model) (P k : Z),
  0 < k < 2 ^ 62 -> k mod 4096 = 0 -> P mod page_size = 0 -> 0 < P -> P + k <= alloc_top (m_vmmaps mm) ->
  region_free (vm_reserved (m_vmmaps mm) ++ vm_maps (m_vmmaps mm)) (Z_to_bv 64 P) (Z_to_bv 64 k) = true ->
  mmap_noreserve_backed_ok (Z_to_bv 64 34) mm k = true ->
  (*         (   , lps 7706): a hint-0 grant answers only the placement rule's address *)
  LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mm) (kb_thp (m_kernel mm)) (Z_to_bv 64 0) k (Z_to_bv 64 P) = true ->
  nstep_ok (NMmap 0 k 3 34) mm
    (LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 P) [] [(Z_to_bv 64 P, Z_to_bv 64 k)] [] [] [])
    (mg_model (Z_to_bv 64 P) (Z_to_bv 64 k) mm) [].
Proof.
  intros mm P k Hk Hk4 HPa HP0 HPt HRF HBK HPL.
  pose proof (bv_unsigned_in_range 64 (vm_init_sp (m_vmmaps mm))) as RS.
  assert (HPt' : P + k <= bv_unsigned (vm_init_sp (m_vmmaps mm))) by (unfold alloc_top, stack_max_size in HPt; lia).
  assert (EP : bv_unsigned (Z_to_bv 64 P) = P) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; unfold bv_modulus in RS; lia).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.below_top_not_errno (Z_to_bv 64 P) (m_vmmaps mm) ltac:(rewrite EP; lia)) as NE.
  split.
  - cbn [nstep_rt]. refine (proj2 (nstep_mmap_iff 0 k 3 34 _ _ _ _ _) _); [reflexivity|]. split.
    + rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.grant_eq k ltac:(lia) mm). cbv beta iota. rewrite (proj1 NE). cbv beta iota.
      rewrite (mj_pru k Hk4), HPL, HBK.
      cbn [andb LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.listNN_eqb].
      rewrite !LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl. reflexivity.
    + intros (_ & Hr & _). rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.mmap_refusal in Hr. cbn [eff_ret] in Hr. rewrite (proj1 NE) in Hr.
      discriminate Hr.
  - cbn [mem_granted eff_ret]. exact (proj2 NE).
Qed.

(** the grant's answer decodes to MmOk P below the ceiling *)
Lemma mj_dec : forall P k, 0 < P -> P mod page_size = 0 -> k mod 4096 = 0 -> 0 < k -> P + k <= alloc_ceiling ->
  dec_mmap k [] (LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 P) []
                   [(Z_to_bv 64 P, Z_to_bv 64 k)] [] [] []) = Some (MmOk P).
Proof.
  intros P k H0 Ha Hk4 Hk HC.
  pose proof alloc_ceiling_lt_2p47 as C47.
  assert (EP : bv_unsigned (Z_to_bv 64 P) = P) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
  unfold dec_mmap. cbv beta iota. unfold mmap_addr_ok, mmap_len. rewrite (mj_pru k Hk4), EP.
  rewrite !LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.bv_eqb_refl.
  rewrite (proj2 (Z.eqb_eq _ _) Ha), (proj2 (Z.ltb_lt _ _) H0), (proj2 (Z.leb_le _ _) HC). reflexivity.
Qed.

(** secondary: the grant at P, no chunk-table map, then P + A_UOFF *)
Lemma mj_sec : forall n P (s : St) mm mm', 64512 < n <= SEC_NMAX -> 0 < P -> P mod 4096 = 0 ->
  P + smsz n <= alloc_ceiling ->
  nstep_ok (NMmap 0 (smsz n) 3 34) mm
    (LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 P) [] [(Z_to_bv 64 P, Z_to_bv 64 (smsz n))] [] [] [])
    mm' [] ->
  tpath nstep_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k n s) mm [] (Ok (P + 6144, s)) mm'.
Proof.
  intros n P s mm mm' Hn HP0 HPa HC STEP.
  assert (FP : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_from_primary n = false).
  { change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_from_primary n) with (from_primary n). destruct (from_primary n) eqn:E; [|reflexivity].
    apply (from_primary_iff n ltac:(lia)) in E. lia. }
  pose proof (jc_smsz_ge n ltac:(lia)) as SG.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k. rewrite FP.
  apply mj_bind with (a := P) (s1 := s) (mo1 := mm').
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_grant. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_smsz n) with (smsz n). change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.A_PROT with 3. change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.A_ANON with 34.
    apply mj_bind with (a := MmOk P) (s1 := s) (mo1 := mm').
    + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.msys. apply tpath_enode.
      exists (LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU (Z_to_bv 64 P) [] [(Z_to_bv 64 P, Z_to_bv 64 (smsz n))] [] [] []).
      split; [exact STEP|]. rewrite (mj_dec P (smsz n) HP0 HPa (mj_smsz_al n) ltac:(lia) HC). reflexivity.
    + cbv beta iota. apply mj_ret.
  - cbv beta. apply mj_bind with (a := tt) (s1 := s) (mo1 := mm').
    + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_chunk_table.
      apply mj_bind with (a := [0; 0]) (s1 := s) (mo1 := mm'); [apply mj_pick; reflexivity|].
      cbv beta. cbn [nth]. change (Z.odd 0) with false. cbv iota. apply mj_ret.
    + cbv beta. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.A_UOFF. apply mj_ret.
Qed.
End Model.

(** ** 3. the slot *)

(** (K) between two runtime states of one layout: their models have the same kb_thp (ARTM2's kb conjunct gives it) *)
Definition artm_kbl : Prop :=
  forall (S S' : rtsA) (mo mo' : Model), ARTM_A S mo -> ARTM_A S' mo' -> lay S' = lay S ->
    kb_thp (m_kernel mo') = kb_thp (m_kernel mo).

Section Wrap.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Hypothesis MV : malloc_contractVP.
Variable L : layoutA -> Prop.
(** the ceiling link (see the header) *)
Hypothesis LC : forall l, L l -> l_ACEIL l <= alloc_ceiling.
Hypothesis KB : artm_kbl.

(** the slot at MR := MRSp: the grant's placement premise at the model comes from place_at by MallocJPlace.mjp_place_mm
    ((M) and (K) of MRSp at the slot's start); MRSp at the end by MRSp_artm (secondary) / MRSp_artm_same (primary) *)
Theorem mallc_rtbld : malloc_coreJ nstep_ok nexit mem_node MRSp (RTB_LD L) Prog.ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Proof.
  intros [S g] ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st n lo
    Hn Ha0 Htp Hlen Hcr HART MI CALL UW c HG.
  set (mo0 := cfg_model c).
  pose proof HG as (_ & _ & (ARTM0 & _) & _).
  pose proof HART as (HB & HL & HD).
  pose proof (LC _ HL) as HCe. cbn [fst] in HCe.
  pose proof alloc_ceiling_lt_2p47 as C47.
  eapply J_path.
  - eapply cps_conseq.
    + exact (rtbLD_mallocVP MV L S g (vm_grow mo0) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc m n lo (vm_grow_from_stable mo0) (vm_grow_from_mat mo0)
               ltac:(rewrite MALLOC_NMAX_val; lia) Ha0 Htp Hlen Hcr HART MI CALL (unwind_ok_ch m ra s0 sp UW)).
    + intros c1 <-. destruct HG as (G1 & G2 & (G3 & _) & G4).
      split; [exact G1|]. split; [exact G2|]. split; [split; [exact G3| exact (mj_vg_refl mo0)]| exact G4].
    + intros c1 H1. exact H1.
  - intros mm _. apply mj_silent. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecAProgFree.mtree_malloc_k n st).
  - intros c' mm (S' & p & HAS & Hlive & EL & Hcr' & Hp0 & Hpm & Hpn & TL) HM.
    pose proof HAS as ((AW & MIv & _) & PM & (ARTM' & VG) & HZ).
    destruct (rtb_lay_fields S S' g EL) as (EF & ES & EV).
    (* r6: the end state's sec_wf, for RT_mallocJcore's SH1 step *)
    assert (HSW' : sec_wf S').
    { destruct PM as (m'' & _ & ((AB & _) & _) & _). pose proof (ART_wf S' m'' (proj1 AB)) as (_ & _ & _ & X & _). exact X. }
    (* the leaf: the ghost at (S', g) and the slot's post *)
    assert (QC : exists (Σ' : rts (RTB_LD L)) (ms' : machine_state),
                   GH (RTB_LD L) Σ' ms' c'
                   /\ (exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms'
                        /\ rt_after (RTB_LD L) Σ' (bv_unsigned sp) lo m m'
                        /\ rt_pres (rt_live (RTB_LD L) (S, g)) (rt_frames (RTB_LD L) (S, g)) (bv_unsigned sp) m m'
                        /\ wr_at asegs m' p n /\ acc asegs m' p n
                        /\ rt_live (RTB_LD L) Σ' = (p, n) :: rt_live (RTB_LD L) (S, g)
                        /\ rt_frames (RTB_LD L) Σ' = rt_frames (RTB_LD L) (S, g)
                        /\ rt_sp0 (RTB_LD L) Σ' = rt_sp0 (RTB_LD L) (S, g) /\ rt_vsh (RTB_LD L) Σ' = rt_vsh (RTB_LD L) (S, g)
                        /\ rt_credit (RTB_LD L) Σ' = rt_credit (RTB_LD L) (S, g) - mcost n
                        /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP /\ Prog.ps_so st = Prog.ps_so st)).
    { exists (S', g), (restrict (HID (rt_allow (RTB_LD L) (S', g)) (cfg_model c')) (cfg_ms c')).
      split.
      - destruct HAS as (A1 & _ & _ & A4). split; [exact A1|]. split; [reflexivity|]. split; [split; [exact ARTM'| exact I]| exact A4].
      - destruct PM as (m' & RET & AFT & PRES & WR & ACC). exists m'.
        split; [exact RET|]. split; [exact AFT|]. split; [exact PRES|]. split; [exact WR|]. split; [exact ACC|].
        split; [exact Hlive|]. split; [exact EF|]. split; [exact ES|]. split; [exact EV|]. split; [exact Hcr'|].
        split; [exact Hp0|]. split; [exact Hpm|]. split; [exact Hpn| reflexivity]. }
    (* (K) between the slot's two ends *)
    assert (KE : kb_thp (m_kernel (cfg_model c')) = kb_thp (m_kernel mo0)) by exact (KB S S' mo0 (cfg_model c') ARTM0 ARTM' EL).
    pose proof (MRSp_MRS mm mo0 HM) as HM0.
    destruct (Z_le_gt_dec n 64512) as [Hsm|Hbg0].
    2: assert (Hbg : 64512 < n) by lia.
    + (* primary: the runtime maps are unchanged *)
      destruct TL as [(_ & EM)|(P & HP & _)]; [|lia].
      exists p, st, mm. split; [apply mj_prim; unfold USTACK_TOP in Hpn; lia|].
      split; [|exact QC].
      exact (MRSp_artm_same mm mo0 (cfg_model c') S S' HM
               (malloc_mrs_prim S S' mm mo0 (cfg_model c') HM0 ARTM0 ARTM' EL HSW' VG) KE ARTM0 ARTM' EM).
    + (* secondary *)
      destruct TL as [(Hle & _)|(P & _ & EP & GO & AP & IN & PLa & INC)]; [lia|].
      pose proof (malloc_mrs_sec S S' mo0 (cfg_model c') mm n P HM0 ARTM0 ARTM' MIv AW EL HSW' VG Hbg GO AP IN)
        as (C1 & C2 & C3 & C4 & C5 & MRS').
      pose proof GO as (G0 & G1 & G2 & _).
      pose proof (jc_smsz_ge n Hbg) as SG.
      pose proof (mj_smsz_lt n ltac:(lia)) as SL.
      assert (EPb : bv_unsigned (Z_to_bv 64 P) = P) by (apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecANRa.u64l; lia).
      rewrite EPb in C1, C2, C3.
      (* the placement premise at the model: the rule's answer at the grant-time config moves to mm *)
      destruct PLa as (mo & VGm & ARTMm & PLm).
      assert (PL8 : LinuxProcessSemantics.LinuxProcessSem.Checks.Placement.linux_place_is (m_vmmaps mm)
                      (kb_thp (m_kernel mm)) (Z_to_bv 64 0) (smsz n) (Z_to_bv 64 P) = true).
      { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocJPlace.mjp_place_mm S mo0 mo mm (smsz n) P HM0 ARTM0 VGm ARTMm
                 (MRSp_M mm mo0 HM)); [| lia| exact (mj_smsz_al n)| exact PLm].
        rewrite (MRSp_K mm mo0 HM). symmetry. exact (KB S S mo0 mo ARTM0 ARTMm eq_refl). }
      exists p, st, (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm). split; [|split; [|exact QC]].
      * rewrite EP. apply mj_sec; [rewrite SEC_NMAX_val; lia| lia| exact G1| lia|].
        apply mj_grant_step; [lia| exact (mj_smsz_al n)| exact C1| exact C2| exact C3| exact C4| exact (C5 _)| exact PL8].
      * (* MRSp at the end: the model's maps grow by the grant; every end map is the grant or an old one *)
        apply (MRSp_artm mm mo0 (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm) (cfg_model c') S S' HM MRS' eq_refl KE
                 ARTM0 ARTM').
        { intros e He. change (vm_maps (m_vmmaps (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm)))
            with ((Z_to_bv 64 P, Z_to_bv 64 (smsz n)) :: vm_maps (m_vmmaps mm)). right. exact He. }
        intros e He. destruct (INC e He) as [Ee|Ho]; [right| left; exact Ho].
        change (vm_maps (m_vmmaps (mg_model (Z_to_bv 64 P) (Z_to_bv 64 (smsz n)) mm)))
          with ((Z_to_bv 64 P, Z_to_bv 64 (smsz n)) :: vm_maps (m_vmmaps mm)). left. exact Ee.
Qed.
End Wrap.
