(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fW0c — sessions from a handle at wbits 0 against the same handle at wbits [kc] (pc-inflate,           ;
             I4c). NEW.

    - [zstep_w0h]: one session call (UB.ZL2.I4bRun.zstep) keeps ZL2/Z1fW0b's pair or makes the two handles equal, with the
      same bytes taken, output, return code and message;
    - [zrun_w0h]: a session over a stream [F] gives the same leftover, codes and output from both handles, the
      twin's window being [kcof wrap (hof F)], [hof F] the stream's first two bytes;
    - [zstep_dec_w0h]: a call over all of [F] (I4a's zdecH / zsdecH shape) gives the same from the twin.
    (FutOK_w0h, the distance-bound property carried over, is in ZL2/Z1fW0cFut, outside the cut:           s1.) *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZW0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fW0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fW0b.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The stream's first two bytes *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition hof (F : list Z) : Z := nth 0 F 0 + 256 * nth 1 F 0.

Lemma nth_byte : forall F j, Forall (fun b => 0 <= b < 256) F -> 0 <= nth j F 0 < 256.
Proof.
  intros F j HF. destruct (Nat.lt_ge_cases j (length F)) as [L | L].
  - rewrite Forall_forall in HF. apply HF. apply nth_In. exact L.
  - rewrite nth_overflow by exact L. lia.
Qed.

Lemma hof_rng : forall F, Forall (fun b => 0 <= b < 256) F -> 0 <= hof F < 65536.
Proof. intros F HF. unfold hof. pose proof (nth_byte F 0 HF). pose proof (nth_byte F 1 HF). lia. Qed.

Lemma hof_lo : forall F, Forall (fun b => 0 <= b < 256) F -> Z.land (hof F) 255 = nth 0 F 0.
Proof.
  intros F HF. unfold hof. pose proof (nth_byte F 0 HF) as B0. pose proof (nth_byte F 1 HF) as B1.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256.
  rewrite (Z.mul_comm 256), Z_mod_plus_full. apply Z.mod_small. exact B0.
Qed.

Lemma hof_hi : forall F, Forall (fun b => 0 <= b < 256) F -> Z.shiftr (hof F) 8 = nth 1 F 0.
Proof.
  intros F HF. unfold hof. pose proof (nth_byte F 0 HF) as B0. pose proof (nth_byte F 1 HF) as B1.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  rewrite (Z.mul_comm 256), Z_div_plus_full by lia. rewrite (Z.div_small _ 256 B0). lia.
Qed.

Lemma nth_map_mod : forall l j, nth j (map (fun v => v mod 256) l) 0 = (nth j l 0) mod 256.
Proof. induction l as [|a l IH]; intros [|j]; cbn; [reflexivity | reflexivity | reflexivity | apply IH]. Qed.

Lemma nth_mid : forall (pre inb tl : list Z) j, (j < length inb)%nat ->
  nth j inb 0 = nth (length pre + j) (pre ++ inb ++ tl) 0.
Proof.
  intros pre inb tl j Hj. rewrite app_nth2 by lia. replace (length pre + j - length pre)%nat with j by lia.
  rewrite app_nth1 by exact Hj. reflexivity.
Qed.

(** The call's input [inb], after [pre] in F, holds the header's bytes the state has not taken. *)
Lemma HDRc_of : forall h kc s pre inb tl F, S0h h kc s -> Forall (fun b => 0 <= b < 256) F -> h = hof F ->
  pre ++ inb ++ tl = F -> (is_mode s = HEAD -> is_bits s = 8 * zlength pre) ->
  HDRc h s (map (fun v => v mod 256) inb).
Proof.
  intros h kc s pre inb tl F _ HF Hh E HB Hm. specialize (HB Hm).
  assert (Hzm : zlength (map (fun v => v mod 256) inb) = zlength inb)
    by (unfold zlength; rewrite length_map; reflexivity).
  rewrite Hzm. unfold zlength in *.
  assert (Hb : forall j, (j < length inb)%nat -> nth j (map (fun v => v mod 256) inb) 0 = nth (length pre + j) F 0).
  { intros j Hj. rewrite nth_map_mod, (nth_mid pre inb tl j Hj), E. apply Z.mod_small. apply nth_byte. exact HF. }
  subst h. split.
  - intros B0. rewrite B0 in HB. assert (Lp : length pre = 0%nat) by lia.
    split; intros X.
    + rewrite (Hb 0%nat ltac:(lia)), Lp. symmetry. apply hof_lo. exact HF.
    + rewrite (Hb 1%nat ltac:(lia)), Lp. symmetry. apply hof_hi. exact HF.
  - intros B8 X. rewrite B8 in HB. assert (Lp : length pre = 1%nat) by lia.
    rewrite (Hb 0%nat ltac:(lia)), Lp. symmetry. apply hof_hi. exact HF.
Qed.

(** ** One session call, and a session *)

Section Sess.
Context {ptr : Type}.

Definition ZRh (h kc B N : Z) (t t' : istate ptr * Z * list Z * Z * option (list Z)) : Prop :=
  match t, t' with (i1, u1, o1, rc1, m1), (i1', u1', o1', rc1', m1') =>
    u1' = u1 /\ o1' = o1 /\ rc1' = rc1 /\ m1' = m1
    /\ (i1' = i1 \/ (i1' = iwb i1 kc /\ S0h h kc (ii_x i1)
                     /\ (is_mode (ii_x i1) = HEAD -> is_bits (ii_x i1) = B + 8 * u1 /\ 0 <= u1 <= N)))
  end.

Lemma ifin_w0h : forall h kc B N (i : istate ptr) w s s' zr,
  SRh h kc B N (zr_consumed zr) s s' -> ZRh h kc B N (ifin i w (s, zr)) (ifin (iwb i kc) w (s', zr)).
Proof.
  intros h kc B N i w s s' zr [-> | (-> & HS & HH)]; unfold ifin; cbn [ZRh ii_x ii_s iwb].
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. left; reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    right. split; [reflexivity|]. split; [exact HS | exact HH].
Qed.

Theorem zstep_w0h : forall iv (i : istate ptr) inb ao a fl h kc B, S0h h kc (ii_x i) ->
  HDRc h (ii_x i) (map (fun v => v mod 256) inb) -> (is_mode (ii_x i) = HEAD -> B = is_bits (ii_x i)) ->
  ZRh h kc B (zlength inb) (zstep iv i inb ao a fl) (zstep iv (iwb i kc) inb ao a fl).
Proof.
  intros iv i inb ao a fl h kc B HS HD HB. pose proof (zlength_nonneg inb) as N0.
  unfold zstep. destruct (negb (izc_ok inb ao)) eqn:Eok.
  { cbn [ZRh]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    right. split; [reflexivity|]. split; [exact HS|]. intros Hm. rewrite (HB Hm). split; lia. }
  assert (EN : zlength (zc_input (izc i inb ao)) = zlength inb).
  { cbn [izc zc_input]. unfold zlength. rewrite length_map. reflexivity. }
  assert (HN : zlength (zc_input (izc i inb ao)) < rt_bud).
  { rewrite EN. unfold izc_ok in Eok. destruct (Z.of_nat (length inb) + 4 <? rt_bud) eqn:E1;
      [| cbn in Eok; discriminate].
    apply Z.ltb_lt in E1. unfold zlength. lia. }
  change (izc (iwb i kc) inb ao) with (izc i inb ao). cbv beta zeta.
  change (ii_x (iwb i kc)) with (iset_wbits (ii_x i) kc). change (ii_w (iwb i kc)) with (ii_w i).
  pose proof (inflate_p_w0h iv None h kc B (ii_x i) (izc i inb ao) fl HS HD HN HB) as (P1 & P2 & P3).
  rewrite EN in P3.
  destruct (inflate_p iv None (ii_x i) (izc i inb ao) fl) as [[s1 zr1] k1].
  destruct (inflate_p iv None (iset_wbits (ii_x i) kc) (izc i inb ao) fl) as [[s1' zr1'] k1'].
  cbn [fst snd] in P1, P2, P3 |- *. subst zr1' k1'.
  destruct (ii_w i) as [p|]; [apply ifin_w0h; exact P3|].
  destruct k1 as [n|]; [| apply ifin_w0h; exact P3].
  destruct a as [[pw jw]|].
  - pose proof (inflate_p_w0h iv (Some (IB_WINDOW, jorc jw)) h kc B (ii_x i) (izc i inb ao) fl HS HD HN HB)
      as (Q1 & _ & Q3).
    rewrite EN in Q3.
    destruct (inflate_p iv (Some (IB_WINDOW, jorc jw)) (ii_x i) (izc i inb ao) fl) as [[s2 zr2] k2].
    destruct (inflate_p iv (Some (IB_WINDOW, jorc jw)) (iset_wbits (ii_x i) kc) (izc i inb ao) fl)
      as [[s2' zr2'] k2'].
    cbn [fst snd] in Q1, Q3 |- *. subst zr2'. apply ifin_w0h. exact Q3.
  - pose proof (inflate_den_w0h iv h kc B (ii_x i) (izc i inb ao) fl HS HD HN HB) as (Q1 & Q3).
    rewrite EN in Q3.
    destruct (inflate_den iv (ii_x i) (izc i inb ao) fl) as [s2 zr2].
    destruct (inflate_den iv (iset_wbits (ii_x i) kc) (izc i inb ao) fl) as [s2' zr2'].
    cbn [fst snd] in Q1, Q3 |- *. subst zr2'. apply ifin_w0h. exact Q3.
Qed.

Theorem zrun_w0h : forall iv ops (i : istate ptr) u h kc F pre rest,
  S0h h kc (ii_x i) -> Forall (fun b => 0 <= b < 256) F -> h = hof F ->
  pre ++ u ++ zfed ops ++ rest = F -> (is_mode (ii_x i) = HEAD -> is_bits (ii_x i) = 8 * zlength pre) ->
  snd (fst (fst (zrun iv (iwb i kc) u ops))) = snd (fst (fst (zrun iv i u ops)))
  /\ snd (fst (zrun iv (iwb i kc) u ops)) = snd (fst (zrun iv i u ops))
  /\ snd (zrun iv (iwb i kc) u ops) = snd (zrun iv i u ops).
Proof.
  intros iv ops. induction ops as [|o ops IH]; intros i u h kc F pre rest HS HF Hh E HB.
  - cbn [zrun fst snd]. split; [reflexivity|]. split; reflexivity.
  - cbn [zrun].
    assert (Zc : zfed (o :: ops) = zf_extra o ++ zfed ops) by reflexivity. rewrite Zc in E.
    set (inb := u ++ zf_extra o).
    assert (E' : pre ++ inb ++ (zfed ops ++ rest) = F) by (unfold inb; rewrite <- E; rewrite !app_assoc; reflexivity).
    pose proof (HDRc_of h kc (ii_x i) pre inb (zfed ops ++ rest) F HS HF Hh E' HB) as HD.
    pose proof (zstep_w0h iv i inb (zf_ao o) (zf_alloc o) (zf_fl o) h kc (8 * zlength pre) HS HD
                  (fun Hm => eq_sym (HB Hm))) as Z.
    destruct (zstep iv i inb (zf_ao o) (zf_alloc o) (zf_fl o)) as [[[[i1 us] ob] rc] m].
    destruct (zstep iv (iwb i kc) inb (zf_ao o) (zf_alloc o) (zf_fl o)) as [[[[i1' us'] ob'] rc'] m'].
    destruct Z as (-> & -> & -> & -> & Hi). cbv beta iota.
    destruct Hi as [-> | (-> & HS1 & HH1)].
    + destruct (zrun iv i1 (skipn (Z.to_nat us) inb) ops) as [[[a2 u2] c2] o2]. cbn [fst snd].
      split; [reflexivity|]. split; reflexivity.
    + assert (E2 : (pre ++ firstn (Z.to_nat us) inb) ++ skipn (Z.to_nat us) inb ++ zfed ops ++ rest = F).
      { rewrite <- app_assoc, (app_assoc (firstn _ inb) (skipn _ inb)), firstn_skipn. exact E'. }
      assert (HB2 : is_mode (ii_x i1) = HEAD -> is_bits (ii_x i1) = 8 * zlength (pre ++ firstn (Z.to_nat us) inb)).
      { intros Hm1. destruct (HH1 Hm1) as (Hb1 & Hu). rewrite Hb1, zlength_app.
        unfold zlength in *. rewrite length_firstn. lia. }
      destruct (IH i1 (skipn (Z.to_nat us) inb) h kc F (pre ++ firstn (Z.to_nat us) inb) rest HS1 HF Hh E2 HB2)
        as (R1 & R2 & R3).
      destruct (zrun iv i1 (skipn (Z.to_nat us) inb) ops) as [[[a2 u2] c2] o2].
      destruct (zrun iv (iwb i1 kc) (skipn (Z.to_nat us) inb) ops) as [[[a2' u2'] c2'] o2'].
      cbn [fst snd] in R1, R2, R3 |- *. rewrite R1, R2, R3. split; [reflexivity|]. split; reflexivity.
Qed.

(** A call over all of [F] from a handle with no bits held: the same from the twin. *)
Lemma zstep_dec_w0h : forall iv (i : istate ptr) F ao a fl kc, S0h (hof F) kc (ii_x i) -> is_bits (ii_x i) = 0 ->
  Forall (fun b => 0 <= b < 256) F ->
  forall i1 u1 o1 rc1 m1, zstep iv i F ao a fl = (i1, u1, o1, rc1, m1) ->
  exists i1', zstep iv (iwb i kc) F ao a fl = (i1', u1, o1, rc1, m1).
Proof.
  intros iv i F ao a fl kc HS B0 HF i1 u1 o1 rc1 m1 E.
  assert (EF : [] ++ F ++ [] = F) by (cbn [app]; apply app_nil_r).
  pose proof (HDRc_of (hof F) kc (ii_x i) [] F [] F HS HF eq_refl EF ltac:(intros _; rewrite B0; reflexivity)) as HD.
  pose proof (zstep_w0h iv i F ao a fl (hof F) kc 0 HS HD (fun _ => eq_sym B0)) as Z. rewrite E in Z.
  destruct (zstep iv (iwb i kc) F ao a fl) as [[[[i1' u1'] o1'] rc1'] m1'].
  destruct Z as (-> & -> & -> & -> & _). exists i1'. reflexivity.
Qed.

End Sess.

End RtBudS.
