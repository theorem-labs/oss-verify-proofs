(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsJ — EXTRA and the rest of the gzip header (pc-inflate,           ; Z1's S2)

    - [MonoAt m dI dO V u]: [MonoA]'s clauses at one pair; [MonoA_gs_dep]: a [gs] head whose tail may use the state.
    - [BoolAt]: a boolean block whose [false] leaves the smaller side starved; [MonoAt_bool].
    - [extra_block_at]: EXTRA's skip loop is such a block (the smaller side says [false] only when it ran out).
    - [MonoA_EXTRA], [MonoA_EXLEN], [MonoA_OS], [MonoA_TIME], [MonoA_FLAGS], [MonoA_HEAD]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsI.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition MonoAt {A} (m : AM A) dI dO V u : Prop :=
  (forall a V1, m V = ARun a V1 -> exists u1, m u = ARun a u1 /\ More dI dO V1 u1)
  /\ (forall rc V1, m V = ARet rc V1 -> exists u1, m u = ARet rc u1 /\ More dI dO V1 u1)
  /\ (forall V1, m V = ALeave V1 -> (exists u1, m u = ALeave u1 /\ More dI dO V1 u1) \/ Starved V1).

Lemma MonoA_gs_dep : forall {B} (f : inflate_state -> AM B),
  (forall dI dO V u, More dI dO V u -> MonoAt (f (w_s V)) dI dO V u) -> MonoA (abind (gs (fun s => s)) f).
Proof.
  intros B f H dI dO V u M. pose proof (mo_s _ _ _ _ M) as Hs. unfold abind, gs. cbv beta iota.
  rewrite Hs. exact (H dI dO V u M).
Qed.

Definition BoolAt (b : AM bool) dI dO V u : Prop :=
  (forall V1, b V = ARun true V1 -> exists u1, b u = ARun true u1 /\ More dI dO V1 u1)
  /\ (forall V1, b V = ARun false V1 -> Starved V1)
  /\ (forall V1, b V <> ALeave V1) /\ (forall rc V1, b V <> ARet rc V1).

Lemma MonoAt_bool : forall (b : AM bool) (k : AM unit) dI dO V u, BoolAt b dI dO V u -> MonoA k ->
  MonoAt (do ok <- b ; if ok then k else aleave) dI dO V u.
Proof.
  intros b k dI dO V u (N1 & N2 & N3 & N4) Hk.
  unfold MonoAt, abind. destruct (b V) as [[|] V1 | V1 | rc V1] eqn:E.
  - destruct (N1 V1 eq_refl) as (u1 & Eu & M1). rewrite Eu. exact (Hk dI dO V1 u1 M1).
  - split; [|split].
    + intros a V2 F. discriminate F.
    + intros rc V2 F. discriminate F.
    + intros V2 F. injection F as <-. right. exact (N2 V1 eq_refl).
  - exfalso. exact (N3 V1 eq_refl).
  - exfalso. exact (N4 rc V1 eq_refl).
Qed.

(** ** EXTRA *)

Definition extra_blk (s : inflate_state) : AM bool :=
  if negb (Z.land (is_flags s) 1024 =? 0) then
    do r <- gr (fun r => r) ;
    let copy := is_length s in
    let copy := if ir_have r <? copy then ir_have r else copy in
    (if negb (copy =? 0) then
       (if hcrc_on s then crc_input copy else aret tt) ;;
       ur (fun r => irset_next (irset_have r ((ir_have r - copy))) (ir_next r + copy)) ;;
       us (fun s => iset_length s (wrap32 (is_length s - copy)))
     else aret tt) ;;
    do s <- gs (fun s => s) ;
    if negb (is_length s =? 0) then aret false else aret true
  else aret true.

Ltac more_close Hs Hnx Hhv Hpt Hlf Hhd Hbt Hin Hou Hrt Hip :=
  constructor; cbn [w_s w_c w_r wset_s wset_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret
                    irset_next irset_have];
  first [ reflexivity | assumption
        | (rewrite ?Hs, ?Hnx, ?Hhv, ?Hpt, ?Hlf, ?Hhd, ?Hbt, ?Hin, ?Hou, ?Hrt; rewrite ?wrap32_id by lia;
           first [reflexivity | lia])
        | (intros i Hi; apply Hip; rewrite ?wrap32_id in Hi by lia; lia)
        | apply wrap32_range | (rewrite ?wrap32_id by lia; lia) ].

Lemma is_length_check : forall s v, is_length (iset_check s v) = is_length s.
Proof. reflexivity. Qed.

Lemma extra_block_at : forall dI dO V u, More dI dO V u -> 0 <= is_length (w_s V) < 2 ^ 32 ->
  BoolAt (extra_blk (w_s V)) dI dO V u.
Proof.
  intros dI dO V u M HLr. pose proof M as M'. more_open M'.
  unfold BoolAt, extra_blk. destruct (negb (Z.land (is_flags (w_s V)) 1024 =? 0)).
  2: { split; [|split; [|split]].
       - intros V1 E. injection E as <-. exists u. split; [reflexivity | exact M].
       - intros V1 E. discriminate E.
       - intros V1 E. discriminate E.
       - intros rc V1 E. discriminate E. }
  cbv [abind gr gs aret ur us crc_input]. cbv zeta.
  set (L := is_length (w_s V)) in *.
  destruct (Z.ltb_spec (ir_have (w_r V)) L) as [HL|HL].
  - (* the smaller side runs out first: [false], starved *)
    destruct (Z.eqb_spec (ir_have (w_r V)) 0) as [H0|H0]; cbn [negb].
    + cbv beta iota. cbn [w_s wset_s wset_r]. try fold L.
      destruct (Z.eqb_spec L 0) as [L0|L0]; [lia|]. cbn [negb].
      split; [|split; [|split]].
      * intros V1 E. discriminate E.
      * intros V1 E. injection E as <-. left. exact H0.
      * intros V1 E. discriminate E.
      * intros rc V1 E. discriminate E.
    + destruct (hcrc_on (w_s V)); cbv beta iota; cbn [w_s w_r wset_s wset_r];
      rewrite ?is_length_check, ?is_length_set; try fold L;
      (destruct (negb (_ =? 0)) eqn:El;
       [ (split; [|split; [|split]]);
         [ intros V1 E; discriminate E
         | intros V1 E; injection E as <-; left; cbn [w_r wset_r wset_s ir_have irset_next irset_have];
           rewrite Z.sub_diag; reflexivity
         | intros V1 E; discriminate E
         | intros rc V1 E; discriminate E ]
       | exfalso; apply negb_false_iff, Z.eqb_eq in El; unfold L in *; rewrite ?wrap32_id in El by lia; lia ]).
  - (* both copy the whole field *)
    assert (Hu : ~ (ir_have (w_r u) < L)) by lia.
    rewrite (proj2 (Z.ltb_ge (ir_have (w_r u)) L)) by lia.
    assert (Esl : arr_slice (ic_input (w_c u)) (ir_next (w_r u)) L = arr_slice (ic_input (w_c V)) (ir_next (w_r V)) L).
    { rewrite Hnx. apply arr_slice_agree; [unfold L; lia|]. intros i Hi. apply Hip. lia. }
    destruct (Z.eqb_spec L 0) as [L0|L0]; cbn [negb]; cbv beta iota.
    + cbn [w_s]. rewrite Hs. fold L. rewrite L0. cbn [negb Z.eqb].
      split; [|split; [|split]].
      * intros V1 E. injection E as <-. exists u. split; [reflexivity | exact M].
      * intros V1 E. discriminate E.
      * intros V1 E. discriminate E.
      * intros rc V1 E. discriminate E.
    + destruct (hcrc_on (w_s V)); cbv beta iota; cbn [w_s w_c w_r wset_s wset_r];
      rewrite ?Esl, ?Hs, ?Hnx, ?Hhv, ?is_length_check, ?is_length_set, ?Z.sub_diag; change (wrap32 0) with 0; cbn [negb Z.eqb];
      ((split; [|split; [|split]]);
       [ intros V1 E; injection E as <-; eexists; split; [reflexivity|];
         more_close Hs Hnx Hhv Hpt Hlf Hhd Hbt Hin Hou Hrt Hip
       | intros V1 E; discriminate E
       | intros V1 E; discriminate E
       | intros rc V1 E; discriminate E ]).
Qed.

Lemma MonoAt_gs : forall {B} (f : inflate_state -> AM B) dI dO V u, w_s u = w_s V ->
  MonoAt (f (w_s V)) dI dO V u -> MonoAt (abind (gs (fun s => s)) f) dI dO V u.
Proof. intros B f dI dO V u Hs H. unfold MonoAt, abind, gs in *. cbv beta iota. rewrite Hs. exact H. Qed.

Lemma MonoAt_EXTRA : forall dI dO V u, More dI dO V u -> 0 <= is_length (w_s V) < 2 ^ 32 -> MonoAt arm_EXTRA dI dO V u.
Proof.
  intros dI dO V u M HL. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_EXTRA. apply MonoAt_gs; [exact Hs|].
  apply MonoAt_bool; [exact (extra_block_at dI dO V u M HL) |].
  apply MonoA_bind; [apply MonoA_us | intros _]. apply MonoA_bind; [apply MonoA_set_mode | intros _].
  apply MonoA_NAME.
Qed.

Lemma MonoCP_EXTRA : forall dsp, MonoCP match_rng dsp arm_EXTRA.
Proof.
  intros dsp dI dO V u M R. destruct R as (_ & _ & _ & HL & _).
  destruct (MonoAt_EXTRA dI dO V u M HL) as (R1 & R2 & R3). split; [|split; [exact R2 | exact R3]].
  intros V1 E. destruct (R1 tt V1 E) as (u1 & Eu & M1). exists u1. split; [exact Eu|].
  exists u1. split; [exact M1 | left; reflexivity].
Qed.

Lemma MonoCP_EXLEN : forall dsp, MonoCP match_rng dsp arm_EXLEN.
Proof. intros dsp. unfold arm_EXLEN, CRC2. mcp. apply MonoCP_EXTRA. Qed.

Lemma MonoCP_OS : forall dsp, MonoCP match_rng dsp arm_OS.
Proof. intros dsp. unfold arm_OS, CRC2. mcp. apply MonoCP_EXLEN. Qed.

Lemma MonoCP_TIME : forall dsp, MonoCP match_rng dsp arm_TIME.
Proof. intros dsp. unfold arm_TIME, CRC4. mcp. apply MonoCP_OS. Qed.

Lemma MonoCP_FLAGS : forall dsp, MonoCP match_rng dsp arm_FLAGS.
Proof. intros dsp. unfold arm_FLAGS, CRC2. mcp. apply MonoCP_TIME. Qed.

Lemma MonoA_HEAD : forall iv, MonoA (arm_HEAD iv).
Proof. intros iv. unfold arm_HEAD, CRC2. monoa. Qed.
