(** * ZL2W.RtM2Run — the run's core, concretely (plain 1.3.1 image): the harness-visible cells of rt_run related to
      the model's run ([rcells]), plus the two zlib streams' private parts ([dsr] / [isr]: the streams' bytes from
      offset 48 on and the blocks zlib owns), which the zlib contracts are stated over.  [rcore_c] / [rown_c] are
      RtM2MemDefs's [rcore] / [rown] at this split; the laws M2-mem assumes of them follow from the streams' own.
      First contract proved over them: stream_done ([rt_stream_done_spec]), from its walk.

    rt_run: pl 0, ds 8, is 120 (z_stream: next_in 0, avail_in 8, total_in 16, next_out 24, avail_out 32,
    total_out 40, then zlib's own 64 bytes), cbuf 232, obuf 240, ik 248, inf_end 256 (int). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts asan_ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2W.RtImage asan_ubsan_agrees.ZL2W.U_rt_plan_chain asan_ubsan_agrees.ZL2W.RtM2Defs asan_ubsan_agrees.ZL2W.RtM2Kit asan_ubsan_agrees.ZL2W.RtM2Whole asan_ubsan_agrees.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_stream_done.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** a z_stream's first 48 bytes: next_in, avail_in, total_in, next_out, avail_out, total_out *)
Definition zpub (nin ain tin nout aout tout : Z) (p1 p2 : list byte) : list cell :=
  [C8 (wz nin); C4 (wz ain); CB 4 p1; C8 (wz tin); C8 (wz nout); C4 (wz aout); CB 4 p2; C8 (wz tout)].

(** the run's two buffers, as malloc gave them: nonzero, below 2^63, and apart *)
Definition bufs_ok (cb ob : Z) : Prop :=
  0 < cb /\ cb + RT_PIECE_MAX < 2 ^ 63 /\ 0 < ob /\ ob + RT_PIECE_MAX < 2 ^ 63
  /\ (cb + RT_PIECE_MAX <= ob \/ ob + RT_PIECE_MAX <= cb).

(** a word cell reads its value modulo 2^64 *)
Lemma wz_mod : forall x, wz (x mod 2 ^ 64) = wz x.
Proof. intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Zmod_mod. Qed.

Section Run.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hstk : rt_hcallee -> Z.
(** the deflate / inflate stream's private part at the z_stream [S] (bytes S + 48 .. S + 112 and zlib's blocks) *)
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.

(** a stream's private part reads only S + 48 .. S + 112 and its blocks (gzio's zrd_keep_law / zri_keep_law) *)
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.

Lemma apart_outside : forall W V x, apart_iv W V -> ~ outside V x -> outside W x.
Proof.
  intros W V x H Hn. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [|exact (IH H2)].
  intros Hx. apply Hn. clear - H1 Hx. induction V as [|[l' h'] V IHV]; cbn; [exact I|].
  inversion H1 as [|? ? Hy Hr]; subst. cbn in Hy. split; [lia| exact (IHV Hr)].
Qed.

Lemma keeps_of_munch : forall W V m m', munch W m m' -> wmono psegs m m' -> apart_iv W V -> keeps psegs V m m'.
Proof.
  intros W V m m' MU WM HA x Hx. split; [apply MU; exact (apart_outside W V _ HA Hx)| apply WM].
Qed.

(** The run's harness-visible cells: the plan pointer, both streams' public prefixes (the unread input's length, its
    bytes for inflate inside cbuf, and the four counters as the model has them), the buffers, the step count and the
    end flag.  r2 (          s1): inflate's next_in is NULL until the first feed, and inside cbuf (or at its end) ever
    after, whether or not input is left. *)
Definition rcells (r : mrun z) (m : mem) (R PL : Z) : Prop :=
  rw_cells psegs m R [C8 (wz PL)]
  /\ (exists (nin nout aout : Z) (p1 p2 : list byte),
        rw_cells psegs m (R + 8) (zpub nin (rlen (m_din z r)) (zc_dtin z (m_ds z r)) nout aout (zc_dtout z (m_ds z r)) p1 p2))
  /\ (exists (nin nout aout : Z) (p1 p2 : list byte),
        rw_cells psegs m (R + 120) (zpub nin (rlen (m_iin z r)) (zc_itin z (m_is z r)) nout aout (zc_itout z (m_is z r)) p1 p2)
        /\ bytes_at psegs m nin (zbytes (m_iin z r)) /\ Forall (fun x => 0 <= x < 256) (m_iin z r)
        /\ ((m_iin z r = [] /\ nin = 0)
            \/ (addr (m_cbuf z r) <= nin /\ nin + rlen (m_iin z r) <= addr (m_cbuf z r) + RT_PIECE_MAX)))
  /\ rw_cells psegs m (R + 232) [C8 (wz (addr (m_cbuf z r))); C8 (wz (addr (m_obuf z r))); C8 (wz (Z.of_nat (m_ik z r)));
                                 C4 (wz (Z.b2z (m_end z r)))]
  /\ rlen (m_din z r) < 2 ^ 31 /\ rlen (m_iin z r) < 2 ^ 31 /\ bufs_ok (addr (m_cbuf z r)) (addr (m_obuf z r))
  /\ wr_at psegs m (addr (m_cbuf z r)) RT_PIECE_MAX /\ wr_at psegs m (addr (m_obuf z r)) RT_PIECE_MAX.

(** RtM2MemDefs's core and owned blocks at this split *)
Definition rcore_c (r : mrun z) (s : St) (m : mem) (R PL : Z) : Prop :=
  rcells r m R PL /\ dsr (m_ds z r) m (R + 8) /\ isr (m_is z r) m (R + 120).

Definition rown_c (r : mrun z) : list (ptr * Z) :=
  dsown (m_ds z r) ++ isown (m_is z r) ++ [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)].

Lemma fp_of_app : forall (O1 O2 : list (ptr * Z)), fp_of addr (O1 ++ O2) = fp_of addr O1 ++ fp_of addr O2.
Proof. intros O1 O2. unfold fp_of. apply map_app. Qed.

Lemma rcells_xport : forall r m m' R PL W,
  rcells r m R PL -> munch W m m' -> wmono psegs m m' ->
  apart_iv W ((R, R + RT_ES) :: fp_of addr (rown_c r)) -> rcells r m' R PL.
Proof.
  intros r m m' R PL W (C0 & (n1 & o1 & a1 & p1 & q1 & C1) & (n2 & o2 & a2 & p2 & q2 & C2 & B2 & FB2 & LU2) & C3 & RG1
                        & RG2 & RG3 & WCB & WOB)
    MU WM HA.
  change ((R, R + RT_ES) :: fp_of addr (rown_c r)) with ([(R, R + RT_ES)] ++ fp_of addr (rown_c r)) in HA.
  apply apart_iv_app in HA. destruct HA as [HR HO].
  unfold rown_c in HO. rewrite !fp_of_app in HO. apply apart_iv_app in HO. destruct HO as [_ HO].
  apply apart_iv_app in HO. destruct HO as [_ HO].
  change (fp_of addr [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)])
    with ([(addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX)] ++ [(addr (m_obuf z r), addr (m_obuf z r) + RT_PIECE_MAX)]) in HO.
  apply apart_iv_app in HO. destruct HO as [HC _].
  assert (DJ : forall A n, R <= A -> A + n <= R + RT_ES -> disjoint_from W A n)
    by (intros A n H1 H2; eapply apart_iv_disjoint; [exact HR| exact H1| exact H2]).
  unfold RT_ES in DJ.
  split; [eapply rw_cells_transport; [exact C0| exact MU| exact WM| cbn [cells_size csize]; apply DJ; lia]|].
  split; [exists n1, o1, a1, p1, q1; eapply rw_cells_transport; [exact C1| exact MU| exact WM|];
          unfold zpub; cbn [cells_size csize]; apply DJ; lia|].
  split.
  { exists n2, o2, a2, p2, q2.
    split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM|]; unfold zpub; cbn [cells_size csize]; apply DJ; lia|].
    split; [| split; [exact FB2| exact LU2]].
    destruct LU2 as [[E0 _]|[L2 U2]].
    - (* no pending inflate input (the run as run_init leaves it): nothing to read *)
      rewrite E0 in B2 |- *. destruct B2 as (B0 & B1 & _). split; [exact B0|]. split; [exact B1|].
      intros i Hi. cbn in Hi. lia.
    - eapply bytes_at_transport; [exact B2| exact MU|].
      unfold zbytes. rewrite length_map. eapply apart_iv_disjoint; [exact HC| exact L2|]. unfold rlen in U2. lia. }
  split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM| cbn [cells_size csize]; apply DJ; lia]|].
  split; [exact RG1|]. split; [exact RG2|]. split; [exact RG3|].
  split; [exact (wr_at_transport psegs m m' _ _ WCB WM)| exact (wr_at_transport psegs m m' _ _ WOB WM)].
Qed.

(** r-R: writability inside a kept interval survives the call (as RtM2FileDefs.wr_at_keeps) *)
Lemma wr_at_keeps_r : forall K (m m' : mem) a n lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= a -> a + n <= hi ->
  wr_at psegs m a n -> wr_at psegs m' a n.
Proof.
  intros K m m' a n lo hi HK Hin H1 H2 (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. destruct (HK (wa (a + i))) as [_ HW]; [| apply HW; apply W2; exact Hi].
  rewrite wa_unsigned by lia. clear - Hin H1 H2 Hi. induction K as [|[l h] K IH]; [contradiction|].
  cbn [outside]. intros [Hn Ho]. destruct Hin as [E|Hin]; [injection E as -> ->; apply Hn; lia| exact (IH Hin Ho)].
Qed.

Lemma rcore_c_xport : rcore_xport z addr rcore_c rown_c.
Proof using St ptr z addr dsr isr dsown isown DSR_K ISR_K.
  intros r s m m' R PL W (RC & DS & IS) MU WM MI HA.
  pose proof HA as HA0.
  change ((R, R + RT_ES) :: fp_of addr (rown_c r)) with ([(R, R + RT_ES)] ++ fp_of addr (rown_c r)) in HA0.
  apply apart_iv_app in HA0. destruct HA0 as [HR HO].
  unfold rown_c in HO. rewrite !fp_of_app in HO. apply apart_iv_app in HO. destruct HO as [HD HO].
  apply apart_iv_app in HO. destruct HO as [HI _].
  unfold RT_ES in HR.
  split; [eapply rcells_xport; [exact RC| exact MU| exact WM| exact HA]|].
  split.
  - eapply DSR_K; [exact DS|]. eapply keeps_of_munch; [exact MU| exact WM|].
    unfold apart_iv in *. eapply Forall_impl; [| apply Forall_and; [exact HR| exact HD]].
    intros iv [H1 H2]. inversion H1 as [|? ? Hx _]; subst. cbn in Hx. constructor; [cbn; lia| exact H2].
  - eapply ISR_K; [exact IS|]. eapply keeps_of_munch; [exact MU| exact WM|].
    unfold apart_iv in *. eapply Forall_impl; [| apply Forall_and; [exact HR| exact HI]].
    intros iv [H1 H2]. inversion H1 as [|? ? Hx _]; subst. cbn in Hx. constructor; [cbn; lia| exact H2].
Qed.

Lemma rcore_c_es : rcore_es z rcore_c.
Proof. intros r es s m R PL H. exact H. Qed.

Lemma rown_c_es : rown_es z rown_c.
Proof. intros r es. reflexivity. Qed.

(** a z_stream prefix's reads: avail_in, total_in, total_out *)
Lemma zpub_reads : forall m S nin ain tin nout aout tout p1 p2,
  rw_cells psegs m S (zpub nin ain tin nout aout tout p1 p2) ->
  ro_cells psegs m (S + 8) [C4 (wz ain)] /\ ro_cells psegs m (S + 16) [C8 (wz tin)]
  /\ ro_cells psegs m (S + 40) [C8 (wz tout)].
Proof.
  intros m S nin ain tin nout aout tout p1 p2 [H _]. unfold zpub in H.
  change [C8 (wz nin); C4 (wz ain); CB 4 p1; C8 (wz tin); C8 (wz nout); C4 (wz aout); CB 4 p2; C8 (wz tout)]
    with ([C8 (wz nin)] ++ [C4 (wz ain)] ++ [CB 4 p1] ++ [C8 (wz tin)] ++ [C8 (wz nout); C4 (wz aout); CB 4 p2]
          ++ [C8 (wz tout)]) in H.
  apply roc_app in H. destruct H as [_ H]. apply roc_app in H. destruct H as [HA H].
  apply roc_app in H. destruct H as [_ H]. apply roc_app in H. destruct H as [HT H].
  apply roc_app in H. destruct H as [_ HO].
  cbn [cells_size csize] in *.
  split; [eapply roc_eq; [exact HA| lia]|]. split; [eapply roc_eq; [exact HT| lia]| eapply roc_eq; [exact HO| lia]].
Qed.

Lemma end_read : forall m A (a b c : word) d, rw_cells psegs m A [C8 a; C8 b; C8 c; C4 d] -> ro_cells psegs m (A + 24) [C4 d].
Proof.
  intros m A a b c d [H _]. change [C8 a; C8 b; C8 c; C4 d] with ([C8 a; C8 b; C8 c] ++ [C4 d]) in H.
  apply roc_app in H. destruct H as [_ H]. eapply roc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

(** ** stream_done's contract, from its walk *)
Hypothesis HSD : 16 <= hstk HStreamDone.

Theorem rt_stream_done_c : rt_stream_done_spec e z addr env frame hstk rcore_c rown_c.
Proof.
  intros Ob r R PL total ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo E (A0 & A1 & RC & SPR & TR & RR) AL ALN FRM.
  unfold RT_RUN in RR. pose proof (bv_unsigned_in_range 64 sp) as SPRG.
  unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & L_ssep & _ & L_own & _).
  pose proof RC as (RCL & DS & IS).
  pose proof RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (n2 & o2 & q2 & p2 & p2' & C2 & _) & C3 & G5 & G6 & _).
  destruct (zpub_reads _ _ _ _ _ _ _ _ _ _ C1) as (_ & DTI & DTO).
  destruct (zpub_reads _ _ _ _ _ _ _ _ _ _ C2) as (IAV & ITI & ITO).
  pose proof (end_read _ _ _ _ _ _ C3) as IEND.
  unfold mstream_done.
  destruct (m_end z r) eqn:EE; cbn [negb]; [| apply (implM_eabort e MON)].
  destruct ((zc_dtin z (m_ds z r) =? total) && (zc_itout z (m_is z r) =? total)
            && (zc_itin z (m_is z r) =? zc_dtout z (m_ds z r))) eqn:EC; cbn [negb]; [| apply (implM_eabort e MON)].
  apply andb_true_iff in EC. destruct EC as [EC EC3]. apply andb_true_iff in EC. destruct EC as [EC1 EC2].
  apply Z.eqb_eq in EC1, EC2, EC3.
  destruct (is_nil (m_iin z r)) eqn:EN; cbn [negb]; [| apply (implM_eabort e MON)].
  assert (LI : rlen (m_iin z r) = 0) by (destruct (m_iin z r); [reflexivity| discriminate]).
  apply (implM_eret e MON).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK.
  eapply evt_mono.
  { apply (U_stream_done.rt_stream_done_proof ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6 F fc m lo R total 1 total (zc_dtout z (m_ds z r) mod 2 ^ 64)
             (zc_dtout z (m_ds z r) mod 2 ^ 64) total 0).
    all: first [exact STK| lia| exact A0| exact A1| exact (L_mi _ _ _ _ _ _ _ E)| idtac].
    - rewrite <- EC1. eapply roc_eq; [exact DTI| lia].
    - rewrite wz_mod. eapply roc_eq; [exact DTO| lia].
    - replace (wz 0) with (wz (rlen (m_iin z r))) by (rewrite LI; reflexivity). eapply roc_eq; [exact IAV| lia].
    - rewrite wz_mod, <- EC3. eapply roc_eq; [exact ITI| lia].
    - rewrite <- EC2. eapply roc_eq; [exact ITO| lia].
    - try rewrite EE in IEND. eapply roc_eq; [exact IEND| lia]. }
  intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI & _).
  assert (SUB : sub_fp [(bv_unsigned sp - 16, bv_unsigned sp)] ((lo, bv_unsigned sp) :: fp_of addr (Ob ++ rown_c r))).
  { intros x Hx. cbn [outside] in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  destruct (L_own c s m m' (Ob ++ rown_c r) sp tp lo E ltac:(eapply munch_weaken; [exact SUB| exact MU]) WM MI) as [E' FR'].
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m'.
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP0. rewrite fp_of_app in SSEP0. apply Forall_app in SSEP0.
  destruct SSEP0 as [SSEPO _].
  split; [reflexivity|]. split; [exact FRM|]. split; [exact E'|]. split; [exact FR'|].
  split.
  { (* r-R: stream_done writes only its frame, so the harness's other blocks are kept *)
    eapply keeps_of_munch; [exact MU| exact WM|]. unfold apart_iv. constructor; [| constructor].
    eapply Forall_impl; [| exact SSEPO]. intros [l h]; cbn [fst snd]; lia. }
  eapply rcore_c_xport; [exact RC| exact MU| exact WM| exact MI|].
  pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP. rewrite fp_of_app in SSEP. apply Forall_app in SSEP. destruct SSEP as [_ SSEP].
  unfold apart_iv. constructor; [| constructor].
  constructor; [cbn [fst snd]; lia|].
  eapply Forall_impl; [| exact SSEP]. intros [l h]; cbn [fst snd]; lia.
Qed.

End Run.
