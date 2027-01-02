(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (       ,           ;                    option (a)):                  over                 , md5                                  *)
(** * W5AB.RTB_write — the runtime write facts of RtEnvBXLaws / RtEnvBXLawsJK2 at the product runtime RTB
      (pc-inflate,           ; the laws at RTBA for g-residue's FUZZJ, g-residue notes/laws-at-RTBA).  NEW.

    [rtb_box_write]: ART_B survives a write to the A world's client set (W_client at an sp >= sp0 - STACK_WIN) and to
    the bodies (all but their last 8 bytes) and the shadows of the 512 class-5 fake frames, busy or free ([W5bod]).
    It is RTB_frame.rtb_frame's proof with the class-5 footprint widened from the busy frames (W5t) to every frame; a
    free frame's bytes are junk in ART_B (fs_free_frames), so they are re-read ([junk_reread]).
    Then the generic runtime facts at RTB:
    - [ART_user_write_RTB] (RtEnvBXLaws / JK2's ART_user_write): a write to user memory (a live block, the stack
      window, a class-5 slot's body but its flag word) keeps ART;
    - [ART_slot_shadow_write_RTB] and its _k form: a write to a class-5 slot's shadow keeps ART at the same state. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_ok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_tlsgetaddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_stackmalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_artfacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB AsanUbsan.ZL2W.RtEnvB0
  AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtEnvBXLaws
  AsanUbsan.ZL2W.RtEnvBXLawsJK2.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.


Local Ltac csz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.

(** ** the class-5 footprint: every frame's body (but its last 8 bytes) and its shadow *)
Definition W5bod (S : rtsA) : list ivl :=
  map (fun p : nat => (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p), frame_addr (l_FSB (lay S)) 5 (Z.of_nat p) + 2040))
      (seq 0 512)
  ++ map (fun p : nat => (shad (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p)),
                          shad (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p)) + 256)) (seq 0 512).

Lemma dsj_W5bod : forall S a n,
  (forall p, 0 <= p < 512 -> a + n <= frame_addr (l_FSB (lay S)) 5 p \/ frame_addr (l_FSB (lay S)) 5 p + 2040 <= a) ->
  (forall p, 0 <= p < 512 ->
     a + n <= shad (frame_addr (l_FSB (lay S)) 5 p) \/ shad (frame_addr (l_FSB (lay S)) 5 p) + 256 <= a) ->
  disjoint_from (W5bod S) a n.
Proof.
  intros S a n X1 X2. unfold W5bod. apply dsj_app; apply dsj_map; rewrite Forall_forall; intros p Hp;
    apply in_seq in Hp; cbn [fst snd].
  - apply X1. lia.
  - apply X2. lia.
Qed.

Lemma sub_bod_box : forall S g m, ART_B (S, g) m -> sub_fp (W5bod S) (W5box (S, g)).
Proof.
  intros S g m0 H x Hx. pose proof (geoB (S, g) m0 H) as (_ & _ & _ & _ & _ & G5).
  unfold FSB_B in G5. cbn [fst] in G5.
  unfold W5box, FSB_B in Hx. cbn [fst outside] in Hx. destruct Hx as (_ & O2 & O3 & _).
  unfold W5bod. apply outside_app; apply outside_map_intro; intros p Hp; apply in_seq in Hp; cbn [fst snd]; intros Hf.
  - rewrite fa5 in Hf. apply O2. lia.
  - rewrite sh5 in Hf by lia. apply O3. lia.
Qed.

(** a cell range below every class-5 frame, inside the fake-stack region, misses the class-5 footprint *)
Lemma dsj_bod_low : forall S g m a n, ART_B (S, g) m -> l_FSB (lay S) <= a -> a + n <= l_FSB (lay S) + 0x509000 ->
  disjoint_from (W5bod S) a n.
Proof.
  intros S g m0 a n H H1 H2. pose proof (geoB (S, g) m0 H) as (GL & G0 & _ & _ & _ & G5).
  unfold FSB_B in GL, G0, G5. cbn [fst] in GL, G0, G5.
  apply dsj_W5bod; intros p Hp.
  - rewrite fa5. left. lia.
  - rewrite sh5 by lia. unfold SHB.
    assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - G5; Z.div_mod_to_equations; lia).
    set (F := l_FSB (lay S) / 8) in *. clearbody F.
    destruct GL as [GL|GL]; [left| right]; lia.
Qed.

(** a busy frame's last word (the flag pointer at +2040) misses the class-5 footprint *)
Lemma dsj_bod_c8 : forall S g m p, ART_B (S, g) m -> 0 <= p < 512 ->
  disjoint_from (W5bod S) (frame_addr (l_FSB (lay S)) 5 p + 2040) 8.
Proof.
  intros S g m0 p H Hp. pose proof (geoB (S, g) m0 H) as (GL & G0 & _ & _ & _ & G5).
  unfold FSB_B in GL, G0, G5. cbn [fst] in GL, G0, G5.
  apply dsj_W5bod; intros q Hq.
  - rewrite !fa5. destruct (Z_le_gt_dec q p); [right| left]; lia.
  - rewrite fa5, sh5 by lia. unfold SHB.
    assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - G5; Z.div_mod_to_equations; lia).
    set (F := l_FSB (lay S) / 8) in *. clearbody F.
    destruct GL as [GL|GL]; [left| right]; lia.
Qed.

(** ** a junk range above the image is re-read after any write that keeps it writable *)
Lemma off_image_some : forall (m : mem) (x : word), img_hull_hi <= bv_unsigned x -> wview asegs m x <> None ->
  m x <> None.
Proof.
  intros m x Hx W E. apply W. unfold wview. rewrite E.
  rewrite (find_segment_above asegs (bv_unsigned x)); [reflexivity| pose proof (bv_unsigned_in_range _ x); lia|].
  apply (forallb_mono_top asegs img_hull_hi); [lia| exact asegs_top].
Qed.

Lemma junk_reread : forall (m m' : mem) a n j, rw_cells asegs m a [CB n j] -> wmono asegs m m' -> img_hull_hi <= a ->
  exists j', rw_cells asegs m' a [CB n j'].
Proof.
  intros m m' a n j [[Hwf Hb] Hw] WM Ha.
  cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  pose proof Hb as (B0 & B1 & _). cbn [cells_bytes cbytes] in B1. rewrite app_nil_r, Hl in B1.
  destruct Hw as (W0 & W1 & W2). cbn [cells_size csize] in W1, W2. rewrite Nat.add_0_r in W1, W2.
  exists (map (fun i : nat => match m' (wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n)).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite length_map, length_seq; reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact B0|].
    split; [rewrite length_map, length_seq; exact B1|].
    intros i Hi. rewrite length_map, length_seq in Hi.
    rewrite nth_error_map, (nth_error_nth' (seq 0 n) 0%nat) by (rewrite length_seq; exact Hi).
    rewrite seq_nth by exact Hi. cbn [option_map Nat.add].
    unfold mrd. destruct (m' (wa (a + Z.of_nat i))) eqn:E; [reflexivity|].
    exfalso. apply (off_image_some m' (wa (a + Z.of_nat i))); [| | exact E].
    + rewrite wa_unsigned by lia. lia.
    + apply WM. apply W2. lia.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [exact W0|]. split; [exact W1|].
    intros i Hi. apply WM. apply W2. exact Hi.
Qed.

(** ** the widened client write *)
Theorem rtb_box_write : forall (S : rtsA) (g : fsst) (m m' : mem) (sp : Z), ART_B (S, g) m ->
  l_sp0 (lay S) - STACK_WIN <= sp ->
  munch (W_client S sp ++ W5bod S) m m' -> wmono asegs m m' -> ART_B (S, g) m'.
Proof.
  intros S g m m' sp H Hsp MU0 WM.
  pose proof H as (HA & FRS & HI & FL & FF0 & OK & HH & BR).
  pose proof (geoB (S, g) m H) as (GL & G0 & G2 & G3 & G4 & G5).
  unfold FSB_B, sp0_B in GL, G0, G2, G3, G4, G5. cbn [fst] in GL, G0, G2, G3, G4, G5.
  pose proof (sub_bod_box S g m H) as SBB. pose proof (sub_box_F S g m H) as SB2.
  assert (MB : munch (W_client S sp ++ W5box (S, g)) m m').
  { refine (munch_weaken _ _ m m' _ MU0). intros x Hx. destruct (outside_app_inv _ _ _ Hx) as (O1 & O2).
    apply outside_app; [exact O1| exact (SBB x O2)]. }
  assert (MF : munch (W_client S sp ++ ([(l_FSB (lay S), l_FSB (lay S) + 0xb09000)]
                                        ++ [(shad (l_FSB (lay S)), shad (l_FSB (lay S) + 0xb09000))])) m m').
  { refine (munch_weaken _ _ m m' _ MB). intros x Hx. destruct (outside_app_inv _ _ _ Hx) as (O1 & O2).
    apply outside_app; [exact O1| exact (SB2 x O2)]. }
  pose proof (art_avoid_client S m sp HA Hsp) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
  assert (HA' : ART_A S m').
  { assert (BF : ART_but_fs S m').
    { apply (ART_transport_but_fs _ S m m' HA MF WM). apply art_avoid_but_fs_app.
      - exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A9 A10)))))))).
      - exact (art_avoid_but_fs_app _ _ S (fsb_avoid S m HA) (fshad_avoid S m HA)). }
    assert (FS' : fs_rep S m').
    { apply (fs_rep_transport _ S m m' (ART_fs S m HA) MB WM). apply fs_avoid_app; [exact A8|].
      exact (fs_avoid_box S g m H). }
    exact (ART_of_but_fs S m' (ART_wf S m HA) BF FS'). }
  pose proof OK as (OKL & OK01). change (NF 5) with 512 in OKL.
  unfold fs_hintv, fs_flags, fs5_busy_rep, FSB_B in HI, FL, FF0, BR. cbn [fst snd] in HI, FL, FF0, BR.
  unfold ART_B, FSB_B, fs5_busy_rep. cbn [fst snd].
  split; [exact HA'|]. split; [exact FRS|].
  split.
  { unfold fs_hintv. apply (rw_cells_transport asegs _ m m' _ _ HI MU0 WM). csz. apply dsj_app.
    - apply (fb_Wc_fsb S g m sp); [exact H| exact Hsp| lia| lia].
    - apply (dsj_bod_low S g m); [exact H| lia| lia]. }
  split.
  { unfold fs_flags. apply (u8arr_transport asegs _ m m' _ _ FL MU0 WM). rewrite length_map, OKL.
    unfold fl_base, flags_off. change (32768 - 2 ^ (15 - 5)) with 31744. apply dsj_app.
    - apply (fb_Wc_fsb S g m sp); [exact H| exact Hsp| lia| lia].
    - apply (dsj_bod_low S g m); [exact H| lia| lia]. }
  split.
  { intros q Hq Hq0. destruct (FF0 q Hq Hq0) as [[j1 J1] [j2 J2]]. change (NF 5) with 512 in Hq.
    split.
    - apply (junk_reread m m' _ _ _ J1 WM). rewrite fa5. unfold img_hull_hi. lia.
    - apply (junk_reread m m' _ _ _ J2 WM). rewrite sh5 by lia. unfold img_hull_hi, SHB.
      assert (0 <= l_FSB (lay S) / 8) by (apply Z.div_pos; lia). lia. }
  split; [exact OK|]. split; [exact HH|].
  rewrite Forall_forall in BR |- *. intros p Hp. destruct (BR p Hp) as (W1 & W2 & W3).
  pose proof (busy_lt512 (S, g) m p H Hp) as P5.
  split; [exact (wr_at_wmono m m' _ _ W1 WM)|]. split; [exact (wr_at_wmono m m' _ _ W2 WM)|].
  apply (rw_cells_transport asegs _ m m' _ _ W3 MU0 WM). csz. apply dsj_app.
  - apply (fb_Wc_fsb S g m sp); [exact H| exact Hsp| rewrite fa5; lia| rewrite fa5; lia].
  - apply (dsj_bod_c8 S g m); [exact H| lia].
Qed.

(** ** a range inside a class-5 frame's body or shadow, or inside the A client set, is in the widened footprint *)
Lemma outside_bod_body : forall S x p, 0 <= p < 512 ->
  frame_addr (l_FSB (lay S)) 5 p <= x < frame_addr (l_FSB (lay S)) 5 p + 2040 -> ~ outside (W5bod S) x.
Proof.
  intros S x p Hp Hx O. unfold W5bod in O. destruct (outside_app_inv _ _ _ O) as (O1 & _).
  pose (fb := fun p0 : nat => (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p0), frame_addr (l_FSB (lay S)) 5 (Z.of_nat p0) + 2040)).
  apply (outside_map_in fb (seq 0 512) (Z.to_nat p) x); [apply in_seq; lia| | exact O1].
  unfold fb. cbn [fst snd]. rewrite Z2Nat.id by lia. exact Hx.
Qed.

Lemma outside_bod_shadow : forall S x p, 0 <= p < 512 ->
  shad (frame_addr (l_FSB (lay S)) 5 p) <= x < shad (frame_addr (l_FSB (lay S)) 5 p) + 256 -> ~ outside (W5bod S) x.
Proof.
  intros S x p Hp Hx O. unfold W5bod in O. destruct (outside_app_inv _ _ _ O) as (_ & O2).
  pose (fs := fun p0 : nat => (shad (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p0)),
                              shad (frame_addr (l_FSB (lay S)) 5 (Z.of_nat p0)) + 256)).
  apply (outside_map_in fs (seq 0 512) (Z.to_nat p) x); [apply in_seq; lia| | exact O2].
  unfold fs. cbn [fst snd]. rewrite Z2Nat.id by lia. exact Hx.
Qed.

Lemma outside_intro : forall (W : list ivl) x, (forall lo hi, In (lo, hi) W -> ~ (lo <= x < hi)) -> outside W x.
Proof.
  induction W as [|[lo hi] W IH]; intros x H; cbn [outside]; [exact I|].
  split; [apply H; left; reflexivity| apply IH; intros lo' hi' I; apply H; right; exact I].
Qed.

(** ** the generic runtime facts at RTB *)

(** RtEnvAXLaws' ART_user_write at RT := RTB, rt_slot5 := slot5_B *)
Theorem ART_user_write_RTB : forall (B : rts RTB) (m m' : mem) W, ART RTB B m -> munch W m m' -> wmono asegs m m' ->
  mem_inv asegs m' -> Forall (RtEnvBXLaws.uivX (rts RTB) (rt_live RTB) (rt_sp0 RTB) slot5_B B) W ->
  Forall RtEnvB5.apart_shA W -> ART RTB B m'.
Proof.
  intros [S g] m m' W H MU WM _ FU _. change (ART_B (S, g) m) in H. change (ART_B (S, g) m').
  apply (rtb_box_write S g m m' (l_sp0 (lay S) - STACK_WIN) H (Z.le_refl _)); [| exact WM].
  refine (munch_weaken _ _ m m' _ MU). intros x Hx. destruct (outside_app_inv _ _ _ Hx) as (O1 & O2).
  apply outside_intro. intros lo hi Hin Hlh. rewrite Forall_forall in FU. specialize (FU (lo, hi) Hin).
  unfold RtEnvBXLaws.uivX in FU. cbn [fst snd] in FU.
  destruct FU as [(p & n & Hpn & P1 & P2)|[(P1 & P2)|(f & (q & Hq & ->) & P1 & P2)]].
  - apply (W_client_cover S (l_sp0 (lay S) - STACK_WIN) x); [| exact O1].
    right. right. left. exists p, n. split; [exact Hpn| lia].
  - apply (W_client_cover S (l_sp0 (lay S) - STACK_WIN) x); [| exact O1].
    left. change (rt_sp0 RTB (S, g)) with (l_sp0 (lay S)) in P1.
    unfold RtEnvBX.STACK_WIN_X, STACK_WIN, UTOP, USTACK_TOP in *. lia.
  - change (FSB_B (S, g)) with (l_FSB (lay S)) in P1, P2.
    apply (outside_bod_body S x q Hq); [| exact O2]. unfold RtM2FsB.rta_ff_size in P2. lia.
Qed.

(** RtEnvAXLaws' ART_slot_shadow_write at RT := RTB (the same state) *)
Lemma rtb_slot_shadow_munch : forall (S : rtsA) (g : fsst) (m m' : mem) W f, ART_B (S, g) m -> slot5_B (S, g) f ->
  munch W m m' -> sub_fp W [RtM2FsB.sha_of f RtM2FsB.rta_ff_size] -> wmono asegs m m' -> ART_B (S, g) m'.
Proof.
  intros S g m m' W f H (q & Hq & ->) MU SUB WM.
  pose proof (geoB (S, g) m H) as (_ & _ & _ & _ & _ & G5). unfold FSB_B in G5. cbn [fst] in G5.
  apply (rtb_box_write S g m m' (l_sp0 (lay S) - STACK_WIN) H (Z.le_refl _)); [| exact WM].
  refine (munch_weaken _ _ m m' _ (munch_weaken _ _ m m' SUB MU)). intros x Hx.
  destruct (outside_app_inv _ _ _ Hx) as (_ & O2). cbn [outside]. split; [| exact I].
  intros Hlh. apply (outside_bod_shadow S x q Hq); [| exact O2].
  unfold RtM2FsB.sha_of, RtM2FsB.rta_ff_size in Hlh. cbn [fst snd] in Hlh. change (FSB_B (S, g)) with (l_FSB (lay S)) in Hlh.
  unfold shad in *. Z.div_mod_to_equations. lia.
Qed.
