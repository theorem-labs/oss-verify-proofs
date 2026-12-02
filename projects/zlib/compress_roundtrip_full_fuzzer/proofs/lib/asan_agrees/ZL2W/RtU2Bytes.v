(** * ZL2W.RtU2Bytes —                           (          s2: U2_BYTES is mine). NEW.

    [u2_bytes_of_fresh : FRESH -> RtCuSpec.U2_BYTES]: a Spec uncompress2 run (Spec.ZHarnessC [u2_loop] at
    [the_zapiC] = Z.ZApiInstC.zinstC) that ends with code 0 wrote bytes.
    [14]                    (zlib 1.4): U2_BYTES now covers every 0 <= n (1.4's uncompress2 has no destLen = 0 buffer,
    so dlen 0 is the ordinary loop) and has no code premise; the run invariant needs only 0 <= dlen, so the proof is
    1.3.1's with 0 < dlen read as 0 <= dlen.

    Each inflate call of the run is the W5 Z/ model's (Z.HarnessSmall.inflate_p at [wans true]).  unit-d's per-call link
    M0J/TrCall.[tr_inflate_p] (under [CPRE]) makes its state and answer the translations of spec/zmodel's, whose output
    is bytes (InflateResultR.[infl_result_ok_uic]) and whose call invariant is kept (InfcCall.[postc] for UIc,
    InfcWb0.[postw] for WCL; the stream ranges come with the answer).  The run invariant [QB] carries the Z/ loop
    invariant (Z.ZApiOkC.UI, kept by W5P ZApiOkCR.u2_step_R at 2^30), UIc / WCL of the translated state, the stream
    ranges, the input bound (2^30) and the bytes so far.

    [FRESH] (UIc and WCL of the translated fresh state) is the state half of [CPRE] at the fresh state:         proves
    CPRE there (           taken by md5, not re-proved here). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prelim ZApi ZApiL ZHarnessL ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import InflateState Inflate HarnessSmall ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import RefZApi RefInflateSafeD RefInflateEqS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZApiInstC InflateCallsC ZApiOkC.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.ZApiOkCR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.HarnessFacts OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvC
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvW OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcCall
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcWb0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateResultR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module SS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState expanded *)
(* kitfix4 alias stage: Module SI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface expanded *)
(* kitfix4 alias stage: Module SH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.HarnessFacts expanded *)
(* kitfix4 alias stage: Module SV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvC expanded *)
(* kitfix4 alias stage: Module SW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvW expanded *)
(* kitfix4 alias stage: Module SIC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall expanded *)
(* kitfix4 alias stage: Module SIV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInv expanded *)
(* kitfix4 alias stage: Module SC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcCall expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module SWb := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcWb0 expanded *)
(* kitfix4 alias stage: Module SR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateResultR expanded *)
(* kitfix4 alias stage: Module TR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr expanded *)
(* kitfix4 alias stage: Module TC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* kitfix4 alias stage: Module OKR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.ZApiOkCR expanded *)
(* kitfix4 alias stage: Module CS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec expanded *)

Local Transparent ZInstC.the_zapiC.

Local Ltac pz := change (@Prelim.zlength) with (@ZIface.zlength) in *; change (@Prelim.ztake) with (@zfirstn Z) in *;
  change (@Prelim.zdrop) with (@zskipn Z) in *.

(** ** small facts *)
Lemma Forall_firstn' : forall (P : Z -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof. intros P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. exact (proj1 H). Qed.

Lemma Forall_skipn' : forall (P : Z -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof. intros P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. exact (proj2 H). Qed.

Lemma Forall_rev_append' : forall (P : Z -> Prop) l acc, Forall P l -> Forall P acc -> Forall P (rev_append l acc).
Proof.
  intros P l. induction l as [|a l IH]; intros acc Hl Ha; cbn [rev_append]; [exact Ha|].
  inversion Hl; subst. apply IH; [assumption | constructor; assumption].
Qed.

(** UR pins the gzip-header pointer to 0, so the head-erased state is the state (pc-inflate's Z2IHC, copied) *)
Lemma iset_head0' : forall s, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.is_head s = 0 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.iset_head s 0 = s.
Proof. intros [] H. cbn in H. subst. reflexivity. Qed.

Lemma ur_head' : forall s, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall.UR s -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.is_head s = 0.
Proof. intros s H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall.UR, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInv.SRNGq in H. tauto. Qed.

Lemma uic_head' : forall s, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvC.UIc s -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvC.UIc (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.iset_head s 0).
Proof. intros s U. pose proof U as (U1 & _). rewrite (iset_head0' s (ur_head' s U1)). exact U. Qed.

(** the stream ranges spec/zmodel's zcall_ok asks *)
Definition zs_rng (z : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zstrm) : Prop :=
  0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zs_total_in z < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zs_total_out z < 2 ^ 64 /\ 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zs_adler z < 2 ^ 64
  /\ - 2 ^ 31 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zs_data_type z < 2 ^ 31.

(** ** the run invariant *)
Section U.
Local Abbreviation u2L := (ZHarnessC.u2L zinstC).

Definition QB (dlen : Z) (y : u2L) : Prop :=
  UI dlen y
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvC.UIc (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trIS (iz_s (ZHarnessC.u2_is zinstC y)))
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvW.WCL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trIS (iz_s (ZHarnessC.u2_is zinstC y)))
  /\ zs_rng (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZS (iz_z (ZHarnessC.u2_is zinstC y)))
  /\ zlength (ZHarnessC.u2_rest zinstC y) <= 1073741824
  /\ Forall (fun b => 0 <= b < 256) (ZHarnessC.u2_orev zinstC y).

(** one step keeps QB; a last step leaves bytes *)
Lemma qb_step : forall dlen y, 0 <= dlen <= 268435456 -> QB dlen y ->
  match ZHarnessC.u2_stepP zinstC true y with
  | inl y' => QB dlen y'
  | inr (Some (x, _)) => Forall (fun b => 0 <= b < 256) (ZHarnessC.u2_orev zinstC x)
  | inr None => True
  end.
Proof.
  intros dlen y Hd (HU & UC & WC & ZR & RL & OB).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.ZApiOkCR.u2_step_R dlen y true ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.ZApiOkCR.RZ_MAX; lia) HU) as ST.
  pose proof HU as (HJ & HB & Hain & Hlen & Hsum & Hrl & Haout & Hleft & Hle).
  revert ST.
  unfold ZHarnessC.u2_stepP, ZHarnessC.u2_refill. cbn [ZApiC.ic_inflate zinstC]. unfold zic_inflate.
  set (is := ZHarnessC.u2_is zinstC y) in *. set (rest := ZHarnessC.u2_rest zinstC y) in *.
  set (ain := ZHarnessC.u2_ain zinstC y) in *. set (len := ZHarnessC.u2_len zinstC y) in *.
  set (aout := ZHarnessC.u2_aout zinstC y) in *. set (left := ZHarnessC.u2_left zinstC y) in *.
  set (orev := ZHarnessC.u2_orev zinstC y) in *.
  unfold ZApiC.ZC_UMAX in *.
  set (ao := if aout =? 0 then (if 4294967295 <? left then 4294967295 else left) else aout).
  set (lf := if aout =? 0 then left - (if 4294967295 <? left then 4294967295 else left) else left).
  set (ai := if ain =? 0 then (if 4294967295 <? len then 4294967295 else len) else ain).
  set (ln := if ain =? 0 then len - (if 4294967295 <? len then 4294967295 else len) else len).
  assert (ER : (let '(ao0, lf0) := if aout =? 0 then (if 4294967295 <? left then 4294967295 else left, left - (if 4294967295 <? left then 4294967295 else left)) else (aout, left) in
                let '(ai0, ln0) := if ain =? 0 then (if 4294967295 <? len then 4294967295 else len, len - (if 4294967295 <? len then 4294967295 else len)) else (ain, len) in
                (ao0, lf0, ai0, ln0)) = (ao, lf, ai, ln)).
  { subst ao lf ai ln. destruct (aout =? 0); destruct (ain =? 0); reflexivity. }
  rewrite ER. clear ER.
  assert (Hao : 0 <= ao <= dlen).
  { subst ao. destruct (Z.eqb_spec aout 0) as [E|E]; [destruct (Z.ltb_spec 4294967295 left)|]; lia. }
  assert (Hai : 0 <= ai <= zlength rest).
  { subst ai. destruct (Z.eqb_spec ain 0) as [E|E]; [destruct (Z.ltb_spec 4294967295 len)|]; lia. }
  pz.
  set (inp := zfirstn ai rest).
  assert (Linp : zlength inp <= zlength rest) by (subst inp; rewrite zlength_zfirstn_min by lia; lia).
  assert (Binp : Forall (fun b => 0 <= b < 256) inp) by (subst inp; unfold zfirstn; apply Forall_firstn'; exact HB).
  set (zc := mkZCall inp ao (iz_z is)).
  assert (HZ : ZC zc).
  { unfold ZC, zc. cbn [zc_avail_out zc_input]. split; [lia|]. split; [lia|]. exact Binp. }
  pose proof (JC_facts is HJ) as (HI & _ & _).
  assert (ZCok : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall.zcall_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZC zc)).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvCall.zcall_ok, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZC, zc. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zc_input OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zc_avail_out OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zc_strm zc_input zc_avail_out zc_strm].
    destruct ZR as (R1 & R2 & R3 & R4).
    split; [exact Binp|]. split; [change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength inp) with (zlength inp); lia|].
    split; [lia|]. exact (conj R1 (conj R2 (conj R3 R4))). }
  assert (N4 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZC zc)) + 4 < 2 ^ 32).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZC, zc. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zc_input zc_input]. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength inp) with (zlength inp). lia. }
  assert (CP : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall.CPRE (iz_s is) zc).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall.CPRE. split; [exact HI|]. split; [exact HZ|]. split; [exact UC|]. split; [exact ZCok|].
    split; [unfold zc; cbn [zc_input]; lia | exact WC]. }
  assert (WA : wans true <> None) by (unfold wans; discriminate).
  pose proof (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.TrCall.tr_inflate_p (wans true) (iz_s is) zc Z_NO_FLUSH CP) (or_introl WA)) as TQ.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateResultR.infl_result_ok_uic OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.ivar_ref (wans true) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trIS (iz_s is)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZC zc) Z_NO_FLUSH
                (uic_head' _ UC) WC ZCok N4) as SRS.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcCall.postc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.ivar_ref (wans true) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trIS (iz_s is)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZC zc) Z_NO_FLUSH UC ZCok N4 WC) as SPC.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InfcWb0.postw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.ivar_ref (wans true) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trIS (iz_s is)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZC zc) Z_NO_FLUSH UC WC ZCok N4) as SPW.
  revert TQ SRS SPC SPW.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.HarnessFacts.inflate_p OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.ivar_ref (wans true) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trIS (iz_s is)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZC zc) Z_NO_FLUSH) as [[ss szr] sask].
  cbn [fst snd]. intros TQ SRS SPC SPW.
  revert TQ.
  destruct (inflate_p (wans true) (iz_s is) zc Z_NO_FLUSH) as [[s' zr] asked].
  cbn [fst snd]. intros TQ.
  injection TQ as Ess Eszr. subst ss szr.
  cbv zeta in SRS. destruct SRS as (R1 & R2 & R3 & R4 & _ & Bo & _).
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trZR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zr_output OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zr_strm] in R1, R2, R3, R4, Bo.
  cbv beta iota zeta.
  destruct (ZHarnessC.u_step_ok ai ao (zr_consumed zr) (zr_output zr) (zr_rc zr)); [| intros _; exact I].
  destruct (zr_rc zr =? ZApi.Z_OK); intros ST.
  - (* the loop goes on: QB at the next state *)
    destruct ST as [HU' _].
    unfold QB. cbn [ZHarnessC.u2_is ZHarnessC.u2_rest ZHarnessC.u2_orev iz_s iz_z].
    split; [exact HU'|]. split; [exact SPC|]. split; [exact SPW|].
    split; [exact (conj R1 (conj R2 (conj R3 R4)))|].
    split.
    + unfold zskipn, zlength in *. rewrite length_skipn. lia.
    + apply Forall_rev_append'; [exact Bo | exact OB].
  - (* the last call *)
    cbn [ZHarnessC.u2_orev]. apply Forall_rev_append'; [exact Bo | exact OB].
Qed.

Lemma qb_iter : forall dlen k y x err, 0 <= dlen <= 268435456 -> QB dlen y ->
  ZHarnessL.iterNL k (ZHarnessC.u2_stepP zinstC true) y = inr (Some (x, err)) ->
  Forall (fun b => 0 <= b < 256) (ZHarnessC.u2_orev zinstC x).
Proof.
  intros dlen k. induction k as [|k IH]; intros y x err Hd Q E.
  - cbn [ZHarnessL.iterNL] in E. discriminate E.
  - cbn [ZHarnessL.iterNL] in E. pose proof (qb_step dlen y Hd Q) as ST.
    destruct (ZHarnessC.u2_stepP zinstC true y) as [y'|[[x' e]|]].
    + exact (IH y' x err Hd ST E).
    + injection E as <- <-. exact ST.
    + discriminate E.
Qed.

(** the state half of CPRE at the fresh state (       's CPRE gives it) *)
Definition FRESH : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvC.UIc (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trIS (iz_s zi_init)) /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateInvW.WCL (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.trIS (iz_s zi_init)).

Lemma qb_init : forall dlen cb, FRESH -> 0 <= dlen <= 268435456 -> zlength cb <= 1073741824 ->
  Forall (fun b => 0 <= b < 256) cb -> QB dlen (ZHarnessC.u2_x0 zinstC dlen cb).
Proof.
  intros dlen cb (FU & FW) Hd Hc Hb.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.ZApiOkCR.UI_init_R dlen cb ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.ZApiOkCR.RZ_MAX; lia) ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.Z.ZApiOkCR.RZ_MAX; lia) Hb) as [HU _].
  split; [exact HU|].
  unfold ZHarnessC.u2_x0. cbn [ZHarnessC.u2_is ZHarnessC.u2_rest ZHarnessC.u2_orev ZApiC.ic_init zinstC].
  split; [exact FU|]. split; [exact FW|].
  split; [vm_compute; repeat split; first [discriminate | reflexivity]|].
  split; [exact Hc | constructor].
Qed.
End U.

(** ** U2_BYTES, given the fresh state's spec half *)
Theorem u2_bytes_of_fresh : FRESH -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtCuSpec.U2_BYTES.
Proof.
  intros FR cb n x err HN HC HB E.   (* [14] U2_BYTES at 1.4: every 0 <= n, no code premise *)
  assert (Hc : zlength cb <= 1073741824) by (unfold RtLoop.rlen in HC; unfold zlength; lia).
  change ZInstC.the_zapiC with zinstC in *.
  unfold ZHarnessC.u2_loop in E. rewrite ZHarnessL.iterZL_nat in E.
  destruct (ZHarnessL.iterNL _ _ _) as [y|r] eqn:EI; [cbv beta in E; discriminate E|].
  subst r.
  apply Forall_rev_append'; [|constructor].
  exact (qb_iter n _ _ x err HN (qb_init n cb FR HN Hc HB) EI).
Qed.
