(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/RT_free_fsb.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*             ,                   (FREE RTB lift, the free walk's footprint).  NEW.
   Twins of the free walk's client lemmas: the same Section, the same closure (the original's arguments less its own
   two trailing ones, x and the aclient fact), concluding that the step's write set misses the whole fake-stack grant
   and its shadow (fsb_miss_pair).  kr_gone_edit's (TWIN path head @local 2) rebuilds the record's own call. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr Asan.Lib.ImageA
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.R_sizeclass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbmiss.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_fsbgeo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.

(** one step's keep, from its munch and its set's miss of the whole grant *)
Lemma fsb_keep_of_pair : forall L W (m m' : word -> option byte), munch W m m' -> fsb_miss_pair L W -> fsb_keep L m m'.
Proof. intros L W m m' MU FW. exact (fsb_keep_munch L W m m' MU (fsb_miss_of_pair L W FW)). Qed.

(** the shadow of [a, a + 8 q) written as (shad a, shad a + q), apart from the grant *)
Lemma fsb_shad_q : forall L, layout_ok L -> forall a q W, 0 <= a -> 0 <= q -> a + 8 * q <= 2 ^ 47 ->
  (a + 8 * q <= l_FSB L \/ l_FSB L + kFakeStackSize <= a) -> (a + 8 * q <= 0x15875 \/ 0x20000 <= a) -> fsb_miss_pair L W ->
  fsb_miss_pair L ((shad a, shad a + q) :: W).
Proof.
  intros L LO a q W Ha Hq Hb HF HW FM.
  replace (shad a + q) with (shad (a + 8 * q)).
  - exact (fsb_shad_ok L LO a (a + 8 * q) W Ha Hb HF HW FM).
  - unfold shad. replace (a + 8 * q) with (a + q * 8) by lia. rewrite Z.div_add by lia. lia.
Qed.

(* RT_freelift, Section FnSep: fn_client (closure Σ m usp HA Hsp, then x and its aclient fact). *)
Section FnSep.
Variables (Σ : rtsA) (m : mem) (usp : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0xF000 <= usp.

Lemma fn_fsb : fsb_miss_pair (lay Σ) (W_fn (l_T (lay Σ)) usp).
Proof using HA Hsp.
  pose proof HA as ((LO & _) & _).
  unfold W_fn.
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_static (lay Σ) LO); [unfold SEGTOP_A; lia| right; lia|].
  apply (fsb_static (lay Σ) LO); [unfold SEGTOP_A; lia| right; lia|].
  apply (fsb_stack (lay Σ) LO); [lia|].
  exact (fsb_miss_pair_nil _).
Qed.
End FnSep.

(* RT_freeA, Section SegA: sa_client (closure Σ m c i n usp HA Hc Hn Hn1 Hsp, then x and its aclient fact). *)
Section SegA.
Variables (Σ : rtsA) (m : mem) (c : Z) (i : nat) (n usp : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hc : 1 <= c <= 31.
Hypothesis Hn : nth_error (r_st (pr Σ c)) i = Some (CkAlloc n).
Hypothesis Hn1 : 1 <= n.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.

Lemma sa_fsb : fsb_miss_pair (lay Σ)
  (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16) n usp).
Proof using HA Hc Hn Hn1 Hsp.
  pose proof HA as ((LO & (RG & _) & _) & _).
  pose proof (RG c Hc) as (U1 & _ & U3 & _ & _ & _ & _ & _ & _ & FS & _).
  rewrite Forall_forall in FS. pose proof (FS _ (nth_error_In _ _ Hn)) as FQ. cbn beta iota in FQ.
  destruct FQ as (_ & Hrz & _).
  pose proof (rz_facts n) as (_ & Rz16).
  assert (Hil : (i < length (r_st (pr Σ c)))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
  pose proof (fg_facts (lay Σ) LO) as (_ & _ & _ & _ & (P0 & _ & P2 & _) & APF & PS & _ & _ & (_ & SPH)).
  unfold l_ACEIL, STACK_WIN in P2. unfold sp_window_hi in SPH.
  pose proof (fg_dnb_ssb (lay Σ) LO) as (GD & AD & GS & AS).
  unfold apart, kFakeStackSize in APF.
  set (S := ClassSize c) in *. set (len := Z.of_nat (length (r_st (pr Σ c)))) in *.
  assert (HS0 : 17 <= S) by lia.
  assert (Hi : Z.of_nat i + 1 <= len) by (unfold len; lia).
  assert (HAB0 : l_SB (lay Σ) + c * 2 ^ 32 <= p_abeg (l_SB (lay Σ)) c i) by (unfold p_abeg; nia).
  assert (HAB1 : p_abeg (l_SB (lay Σ)) c i + S <= l_SB (lay Σ) + c * 2 ^ 32 + kUserCap) by (unfold p_abeg, S, len in *; unfold kUserCap in *; nia).
  assert (HCU : c * 2 ^ 32 + 2 ^ 32 <= 2 ^ 37) by lia.
  assert (Hq : ru8 n / 8 = (n + 7) / 8) by (unfold ru8; rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
  assert (Hq8 : 8 * ((n + 7) / 8) <= n + 7) by (apply Z.mul_div_le; lia).
  assert (Hq0 : 0 <= (n + 7) / 8) by (apply Z.div_pos; lia).
  unfold kUserCap in HAB1.
  unfold W_A1.
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_static (lay Σ) LO); [unfold SEGTOP_A; lia| right; lia|].
  apply (fsb_grant_k (lay Σ) LO (l_DNB (lay Σ)) 0x100000); [exact GD| exact AD| lia| lia|].
  apply (fsb_grant_k (lay Σ) LO (l_SSB (lay Σ)) 0x800000); [exact GS| exact AS| lia| lia|].
  apply (fsb_prb (lay Σ) LO); [lia| lia|].
  rewrite Hq. replace (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16 + 16) with (p_abeg (l_SB (lay Σ)) c i + rz_size n) by lia.
  apply (fsb_shad_q (lay Σ) LO); [lia| lia| lia| unfold kFakeStackSize; lia| first [lia | unfold SEGTOP_A, SHB in *; lia]|].
  apply (fsb_stack (lay Σ) LO); [lia|].
  exact (fsb_miss_pair_nil _).
Qed.
End SegA.

(* RT_freeSA, Section SegAS: ss_client (closure Σ m k s usp HA Hk Hsp, then x and its aclient fact).  The released
   chunk sits in a secondary map, a grant sec_wf keeps apart from the fake stack. *)
Section SegASf.
Variables (Σ : rtsA) (m : mem) (k : nat) (s : secst) (usp : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hk : nth_error (sec Σ) k = Some s.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.

Lemma ss_fsb : fsb_miss_pair (lay Σ)
  (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (s_mb s + 6128) (s_n s) usp).
Proof using HA Hk Hsp.
  pose proof HA as ((LO & _ & _ & SW & _) & _).
  destruct SW as (_ & _ & _ & FS & _). rewrite Forall_forall in FS.
  pose proof (FS s (nth_error_In _ _ Hk)) as (Hn & GR & _ & AF & _).
  unfold W_A1.
  pose proof (smsz_room (s_n s) ltac:(lia)) as HR.
  (* lia's division preprocessing fails in this tree ("No applicable tactic"), so every div / mod is named first *)
  assert (HM : smsz (s_n s) mod 4096 = 0) by (unfold smsz, pg_up; rewrite <- Z.mul_succ_l; apply Z_mod_mult).
  assert (Hr8 : ru8 (s_n s) / 8 * 8 = ru8 (s_n s) /\ s_n s <= ru8 (s_n s) <= s_n s + 7).
  { unfold ru8. pose proof (Z.div_mod (s_n s + 7) 8 ltac:(lia)) as HD. pose proof (Z.mod_pos_bound (s_n s + 7) 8 ltac:(lia)) as HB.
    rewrite (Z.mul_comm 8 ((s_n s + 7) / 8)). rewrite Z.div_mul by lia.
    set (q := (s_n s + 7) / 8) in *. set (r := (s_n s + 7) mod 8) in *. clearbody q r. lia. }
  pose proof (Z.div_mod (smsz (s_n s)) 4096 ltac:(lia)) as HS. rewrite HM, Z.add_0_r in HS. clear HM.
  set (t := ru8 (s_n s) / 8) in *. set (kk := smsz (s_n s) / 4096) in *. clearbody t kk.
  assert (H68 : 6144 + ru8 (s_n s) <= smsz (s_n s)) by lia.
  pose proof GR as (G0 & _ & G2 & _ & G5).
  pose proof (fg_facts (lay Σ) LO) as (_ & _ & _ & _ & (P0 & _ & P2 & _) & APF & PS & _ & _ & (_ & SPH)).
  unfold l_ACEIL, STACK_WIN in P2, G2. unfold sp_window_hi in SPH.
  pose proof (fg_dnb_ssb (lay Σ) LO) as (GD & AD & GS & AS).
  pose proof AF as AF'. unfold apart in AF'.
  apply (fsb_T (lay Σ) LO); [lia| lia|].
  apply (fsb_static (lay Σ) LO); [unfold SEGTOP_A; lia| right; lia|].
  apply (fsb_grant_k (lay Σ) LO (l_DNB (lay Σ)) 0x100000); [exact GD| exact AD| lia| lia|].
  apply (fsb_grant_k (lay Σ) LO (l_SSB (lay Σ)) 0x800000); [exact GS| exact AS| lia| lia|].
  apply (fsb_grant_k' (lay Σ) LO (s_mb s) (smsz (s_n s))); [exact GR| exact AF| lia| lia|].
  apply (fsb_shad_q (lay Σ) LO); [lia| lia| lia| unfold kFakeStackSize; lia| first [lia | unfold SEGTOP_A, SHB in *; lia]|].
  apply (fsb_stack (lay Σ) LO); [lia|].
  exact (fsb_miss_pair_nil _).
Qed.
End SegASf.
