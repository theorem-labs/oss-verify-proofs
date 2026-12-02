(* ASan 1.4 (       ,           ,           s1 (B)): over RtU2Twin0S 1.4 (room = ONE live chunk, at destLen 0 too;
   chain = RT_iface.updw_chw): 1.3.1's frame-room branches go (the frame arm is dead at 1.4), and the chain passes
   through whole.  The Require of W5A/A/Zc_iendA (red at 1.4, no name of it read here) is dropped.  Nothing else
   changes. *)
(** * ZL2W.RtU2InflBr — the INFLJ bridge: inflate's REGION form RW (what             's clone proves) gives its C form
      W (what uncompress2's walks bind), both as cured at           s3 (mmap-port,           ).  NEW.
    [inflate_JdMstmtWI_of_RWE] : RtU2Twin0S.inflate_JdMstmtRWE -> RtU2Twin0S.inflate_JdMstmtWI (        's r6 names),
    at any RT with art_facts.
    The C call at (C, comprc, ain) / (U, uc, no, aout) IS the region call at
      P := C + total_in, inp := comprc's [total_in, total_in + ain) slice, Q := U + no, old := uc's [no, no + aout) slice
    (Zg_infl_iface_flA: zi_inflate = zi_inflatePA Z_NO_FLUSH at that slice, and the same for the window ask).
    W's two premises (          s3) carry the rest:
    - is_wbits = 15: the region form sizes the window at 2 ^ wbits (before: i_wszA; asked: i_wszPA, the post state's,
      15 by         's zi_inflatePA_wbits), which is z_wsize za;
    - INV: the model facts the C post adds, by Z/InflateCall's inflate_p_pure + inflate_m_post(2): the output fits the
      room, and total_in grows by the consumed count (so ni' = C + total_in').
    The output buffer outside the room (uc's prefix and suffix) is unchanged by rt_pres_fp: it is client memory, apart
    from the stream (a frame) and from the state / window chunks (af_live_disj / af_frames_range). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import ZApi ZHarness ZInst ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInstC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_ifaceA.
(* [        ASan 1.4] the Require of W5A/A/Zc_iendA is dropped: no name of it is read here *)
From Stdlib Require Import Permutation.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Transparent the_zapi.

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeS2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateCall OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateEqB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateEqS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.P.Z_deflate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Wbits.
(* kitfix4 alias stage: Module ZAI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst expanded *)
(* kitfix4 alias stage: Module ZIS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState expanded *)
(* kitfix4 alias stage: Module ZRS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeD expanded *)
(* kitfix4 alias stage: Module ZS2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeS2 expanded *)
(* kitfix4 alias stage: Module ZIC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateCall expanded *)
(* kitfix4 alias stage: Module ZEB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateEqB expanded *)
(* kitfix4 alias stage: Module ZES := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateEqS expanded *)
(* kitfix4 alias stage: Module ZHS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall expanded *)
(* kitfix4 alias stage: Module ZDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.P.Z_deflate expanded *)
(* kitfix4 alias stage: Module LM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem expanded *)
(* kitfix4 alias stage: Module WB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Wbits expanded *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
(* kitfix4 alias stage: Module ZAK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit expanded *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2TwinsS OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Twin0S.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)
(* kitfix4 alias stage: Module TW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2TwinsS expanded *)
(* kitfix4 alias stage: Module T0 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Twin0S expanded *)

(** ** list / bytes helpers *)
Lemma br_Forall_firstn : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (firstn n l).
Proof. intros A P n. induction n as [|n IH]; intros [|x l] H; cbn; try constructor; inversion H; subst; auto. Qed.
Lemma br_Forall_skipn : forall {A} (P : A -> Prop) n (l : list A), Forall P l -> Forall P (skipn n l).
Proof. intros A P n. induction n as [|n IH]; intros [|x l] H; cbn; auto. inversion H; subst; auto. Qed.

Lemma br_zl_zfs : forall {A} (l : list A) k n, 0 <= k -> 0 <= n -> k + n <= ZIface.zlength l ->
  ZIface.zlength (zfirstn n (zskipn k l)) = n.
Proof. intros A l k n K N H. unfold ZIface.zlength, zfirstn, zskipn in *. rewrite length_firstn, length_skipn. lia. Qed.

Lemma br_tb_len : forall l, length (to_bytes l) = length l.
Proof. intros l. unfold to_bytes. apply length_map. Qed.
Lemma br_tb_app : forall l1 l2, to_bytes (l1 ++ l2) = to_bytes l1 ++ to_bytes l2.
Proof. intros l1 l2. unfold to_bytes. apply map_app. Qed.
Lemma br_tb_zfs : forall (l : list Z) k n, to_bytes (zfirstn n (zskipn k l)) = firstn (Z.to_nat n) (skipn (Z.to_nat k) (to_bytes l)).
Proof. intros l k n. unfold to_bytes, zfirstn, zskipn. rewrite skipn_map, firstn_map. reflexivity. Qed.

Lemma br_ba_mid : forall m a (bs : list byte) k n, (k + n <= length bs)%nat -> bytes_at asegs m a bs ->
  bytes_at asegs m (a + Z.of_nat k) (firstn n (skipn k bs)).
Proof.
  intros m a bs k n HL H.
  rewrite <- (firstn_skipn k bs) in H. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.bytes_at_app asegs) in H as [_ H].
  rewrite length_firstn, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) in H. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.bytes_at_app asegs) in H as [H _]. exact H.
Qed.

Lemma br_outside_app : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; [exact H2|]. cbn [app outside] in *.
  destruct H1 as [H H1]. split; [exact H| exact (IH W2 x H1 H2)].
Qed.
Lemma br_outside_map : forall (ch : list (Z * Z)) x, (forall q k, In (q, k) ch -> ~ (q <= x < q + k)) ->
  outside (map (fun c => (fst c, fst c + snd c)) ch) x.
Proof.
  induction ch as [|[q k] ch IH]; intros x H; [exact I|]. cbn [map outside fst snd]. split; [exact (H q k (or_introl eq_refl))|].
  apply IH. intros q' k' Hin. apply (H q' k'). right. exact Hin.
Qed.

Lemma br_skipn_split : forall {A} k a (L : list A), (k <= a)%nat -> (a <= length L)%nat ->
  skipn k L = skipn k (firstn a L) ++ skipn a L.
Proof.
  intros A k a L. revert k a. induction L as [|x L IH]; intros k a H1 H2.
  - destruct k, a; cbn; reflexivity.
  - destruct a as [|a]; [destruct k; [reflexivity| lia]|].
    destruct k as [|k]; cbn [skipn firstn app].
    + f_equal. symmetry. apply firstn_skipn.
    + apply IH; cbn [length] in H2; lia.
Qed.

(** zstore of the whole buffer = its prefix, the room's zstore, its suffix *)
Lemma br_zstore3 : forall (uc bs : list Z) no aout, 0 <= no -> 0 <= aout -> no + aout <= ZIface.zlength uc ->
  Z.of_nat (length bs) <= aout ->
  zstore uc no bs = zfirstn no uc ++ zstore (zfirstn aout (zskipn no uc)) 0 bs ++ zskipn (no + aout) uc.
Proof.
  intros uc bs no aout N0 A0 NA BL. unfold ZIface.zlength in NA.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.P.Z_deflate.zstore_at uc no bs) by lia.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.P.Z_deflate.zstore_at (zfirstn aout (zskipn no uc)) 0 bs); [| lia| unfold zfirstn, zskipn; rewrite length_firstn, length_skipn; lia].
  change (Z.to_nat 0) with 0%nat. rewrite firstn_O, skipn_O, app_nil_l.
  unfold zfirstn, zskipn.
  rewrite Z2Nat.inj_add by lia. rewrite Nat.add_comm, <- skipn_skipn.
  set (L := skipn (Z.to_nat no) uc). assert (LL : (Z.to_nat aout <= length L)%nat) by (unfold L; rewrite length_skipn; lia).
  f_equal. rewrite <- app_assoc. f_equal.
  apply br_skipn_split; lia.
Qed.

Section Br.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable R : zrepsA.

Theorem inflate_JdMstmtWI_of_RWE :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Twin0S.inflate_JdMstmtRWE step nexit silent MR RT R -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Twin0S.inflate_JdMstmtWI step nexit silent MR RT R.
Proof using CE__ AR__ step nexit silent MR RT AF R.
  intros H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Twin0S.inflate_JdMstmtWI. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Twin0S.inflate_JdMstmtRWE in H.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
         S C cl U size As w base comprc uc is ain no aout p1 p2 lo s.
  intros E0 E1 E2 PUB ZR LV SOK ENV CH CBY CF CL C0 CC UBY UL U0 UC UCD TI0 AI0 TA A31 N0 O0 NO O31 TO0 TO63 LIVE CRED
         HINV HWB.
  set (tin := i_total_in za is) in *.
  set (inp := zfirstn ain (zskipn tin comprc)).
  set (old := zfirstn aout (zskipn no uc)).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.bytes_at_bound asegs m C _ CBY) as (CB0 & CB1). rewrite br_tb_len in CB1.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.bytes_at_bound asegs m U _ UBY) as (UB0 & UB1). rewrite br_tb_len in UB1.
  assert (CLZ : ZIface.zlength comprc = cl) by exact CL.
  assert (ULZ : ZIface.zlength uc = size) by exact UL.
  unfold ZIface.zlength in CLZ, ULZ.
  assert (ZLI : ZIface.zlength inp = ain) by (apply br_zl_zfs; [lia| lia| unfold ZIface.zlength; lia]).
  assert (ZLO : ZIface.zlength old = aout) by (apply br_zl_zfs; [lia| lia| unfold ZIface.zlength; lia]).
  assert (WS : i_wszA is = z_wsize za) by (unfold i_wszA; rewrite HWB; reflexivity).
  assert (CHN : i_chunksN w As (i_wszA is) = i_chunks w As) by (rewrite WS; apply i_chunksN_ZI).
  assert (EZ : i_inflate za comprc is ain aout true = zi_inflatePA Z_NO_FLUSH inp is aout true) by reflexivity.
  assert (EW : i_wantsGA comprc is ain aout w = i_wantsPA_fl Z_NO_FLUSH inp is aout w) by reflexivity.
  assert (WB1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateState.is_wbits (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.iz_s (fst (fst (fst (fst (zi_inflatePA Z_NO_FLUSH inp is aout true)))))) = 15).
  { rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Wbits.zi_inflatePA_wbits Z_NO_FLUSH inp is aout true HINV ltac:(rewrite HWB; discriminate)). exact HWB. }
  assert (WSP : i_wszPA Z_NO_FLUSH inp is aout = z_wsize za) by (unfold i_wszPA, i_wszA; rewrite WB1; reflexivity).
  assert (ACT : (if i_wantsGA comprc is ain aout w then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA (z_wsize za) else OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret None)
              = (if i_wantsPA_fl Z_NO_FLUSH inp is aout w then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA (i_wszPA Z_NO_FLUSH inp is aout) else OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret None))
    by (rewrite EW, WSP; reflexivity).
  rewrite ACT.
  pose proof ENV as (ART0 & _).
  assert (ZLIp : Prelim.zlength inp = ain) by exact ZLI.
  assert (ZLIu : zlength inp = ain) by exact ZLI.
  assert (ZLOu : zlength old = aout) by exact ZLO.
  (* the buffer outside the room: client memory, outside the call's write set *)
  assert (CLI : forall x, (U <= x < U + no \/ U + no + aout <= x < U + size) ->
            aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x
            /\ outside ([(S, S + ZS_SIZEOF); (U + no, U + no + aout)] ++ map (fun c => (fst c, fst c + snd c)) (i_chunks w As)) x).
  { intros x Hx. destruct SOK as (_ & (fs & ks & INs & S1 & S2) & _).
    pose proof (af_frames_range RT AF Σ m fs ks ART0 INs) as (_ & _ & _ & SAP). pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.fs_size_nonneg ks) as KS.
    destruct UC as (pd & kd & INd & D1 & D2).
    - assert (INL : In (pd, kd) (rt_live RT Σ)) by (rewrite LV; apply in_or_app; right; exact INd).
      split; [right; right; left; exists pd, kd; split; [exact INL| lia]|].
      apply br_outside_app.
      + cbn [outside]. pose proof (SAP pd kd INL) as SP. split; [lia|]. split; [lia| exact I].
      + apply br_outside_map. intros q k Hq.
        destruct (in_split _ _ INd) as (b1 & b2 & EB).
        assert (ELV : rt_live RT Σ = (i_chunks w As ++ b1) ++ (pd, kd) :: b2) by (rewrite LV, EB, <- app_assoc; reflexivity).
        assert (INQ : In (q, k) ((i_chunks w As ++ b1) ++ b2)) by (apply in_or_app; left; apply in_or_app; left; exact Hq).
        pose proof (af_live_disj RT AF Σ m pd kd q k (i_chunks w As ++ b1) b2 ART0 ELV INQ). lia. }
  eapply JM_mono.
  { refine (H Z_NO_FLUSH Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               S (C + tin) (U + no) As w base inp old is aout p1 p2 lo s
               _ E0 E1 E2 _ _ _ SOK ENV _ _ _ _ _ ZLO _ _ _ _ _ _ _ LIVE _).
    - unfold Z_NO_FLUSH. lia.
    - rewrite ?ZLI, ?ZLIp, ?ZLIu. exact PUB.
    - rewrite CHN. exact ZR.
    - rewrite CHN. exact LV.
    - exact CH.
    - unfold inp. rewrite br_tb_zfs. replace (C + tin) with (C + Z.of_nat (Z.to_nat tin)) by lia.
      apply br_ba_mid; [rewrite br_tb_len; lia| exact CBY].
    - unfold inp, zfirstn, zskipn. apply br_Forall_firstn, br_Forall_skipn. exact CF.
    - right. split; [lia|]. destruct CC as (pd & kd & INd & D1 & D2). exists pd, kd. split; [exact INd|]. lia.
    - unfold old. rewrite br_tb_zfs. replace (U + no) with (U + Z.of_nat (Z.to_nat no)) by lia.
      apply br_ba_mid; [rewrite br_tb_len; lia| exact UBY].
    - lia.
    - destruct UC as (pd & kd & INd & D1 & D2). exists pd, kd. split; [exact INd| lia].
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - rewrite WSP, ?ZLI, ?ZLIp, ?ZLIu. exact CRED. }
  rewrite EZ.
  destruct (zi_inflatePA Z_NO_FLUSH inp is aout true) as [[[[is' ai'] ao'] bs] rc] eqn:EZP.
  rewrite ?EZP in WB1. cbn [fst] in WB1.
  (* the model facts the C post adds: the output fits the room; total_in grows by the consumed count *)
  assert (MF : Z.of_nat (length bs) <= aout /\ (rc = Z_OK -> i_total_in za is' = tin + (ZIface.zlength inp - ai'))).
  { unfold zi_inflatePA in EZP. cbv zeta in EZP.
    revert EZP. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.HarnessSmall.inflate_p (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.wans true) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.iz_s is) (zi_zcallPA inp is aout) Z_NO_FLUSH) as [[s2' zr] bq] eqn:EP.
    intros EZP. injection EZP as E_is E_ai E_ao E_bs E_rc. subst is' ai' ao' bs rc.
    assert (HZC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateEqS.ZC (zi_zcallPA inp is aout)).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateEqS.ZC, zi_zcallPA. cbn [zc_avail_out zc_input]. split; [lia|]. split; [lia|].
      unfold inp, zfirstn, zskipn. apply br_Forall_firstn, br_Forall_skipn. exact CF. }
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateCall.inflate_p_pure (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.wans true) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.iz_s is) (zi_zcallPA inp is aout) Z_NO_FLUSH (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateSafeS2.INV_check _ HINV)) as EPP.
    rewrite EP in EPP. cbn [fst] in EPP.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefInflateEqB.inflate_m_post Z_NO_FLUSH (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.iz_s is) (zi_zcallPA inp is aout) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.wans true) (s2', zr) HINV HZC EPP) as (P1 & _).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.InflateCall.inflate_m_post2 Z_NO_FLUSH (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.iz_s is) (zi_zcallPA inp is aout) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.wans true) (s2', zr) HINV HZC EPP) as (Q1 & _).
    cbn [snd] in P1, Q1. unfold zi_zcallPA in P1, Q1. cbn [zc_avail_out zc_input zc_strm] in P1, Q1.
    split; [destruct P1 as [_ P1]; exact P1|].
    intros Erc. destruct (Q1 Erc) as (C1 & C2 & _).
    assert (C1' : 0 <= zr_consumed zr <= ain) by (destruct C1 as [C1a C1b]; split; [exact C1a| rewrite <- ZLI; exact C1b]).
    assert (ETI : i_total_in za (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.mkIZ s2' (zr_strm zr)) = zs_total_in (zr_strm zr)) by reflexivity.
    assert (ETI0 : zs_total_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZApiInst.iz_z is) = tin) by reflexivity.
    unfold zi_zcallPA. cbn [zc_input].
    rewrite ETI, C2, ETI0. rewrite wrap64_id by lia. lia. }
  destruct MF as (BL & TIE).
  assert (WS' : i_wszA is' = z_wsize za) by (unfold i_wszA; rewrite WB1; reflexivity).
  assert (CHN' : forall w0, i_chunksN w0 As (i_wszA is') = i_chunks w0 As) by (intros w0; rewrite WS'; apply i_chunksN_ZI).
  intros r s' Σ' ms' (w' & p1' & p2' & ni' & PSO & WR & POST).
  exists w', p1', p2', ni'. split; [exact PSO|]. split; [rewrite EW; exact WR|].
  destruct POST as ((m' & RS & AFT & PRES & PUB' & NI & ZR' & QBY') & LV' & FR' & SP' & VS' & CR').
  rewrite CHN in PRES. rewrite CHN' in ZR', LV'.
  split; [| split; [exact LV'| split; [exact FR'| split; [exact SP'| split; [exact VS'|]]]]].
  - exists m'. split; [exact RS|]. split; [exact AFT|]. split; [exact PRES|]. split; [exact PUB'|].
    split; [intros Erc; rewrite NI, (TIE Erc); lia|]. split; [exact ZR'|].
    (* the whole buffer: prefix and suffix kept, the room as the region post states it *)
    rewrite (br_zstore3 uc bs no aout N0 O0 ltac:(unfold ZIface.zlength; lia) BL).
    rewrite !br_tb_app.
    assert (AGP : agree_on (fun x => U <= x < U + no \/ U + no + aout <= x < U + size) m m')
      by (apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES); exact CLI).
    assert (LP : length (to_bytes (zfirstn no uc)) = Z.to_nat no)
      by (rewrite br_tb_len; unfold zfirstn; rewrite length_firstn; lia).
    assert (LMD : length (to_bytes (zstore old 0 bs)) = Z.to_nat aout).
    { rewrite br_tb_len. pose proof (ZHarness.zstore_length bs old 0) as ZL0. unfold Prelim.zlength in ZL0.
      unfold ZIface.zlength in ZLO. lia. }
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.bytes_at_app asegs). split.
    + assert (PFX : bytes_at asegs m U (to_bytes (zfirstn no uc))).
      { pose proof UBY as UB. rewrite <- (firstn_skipn (Z.to_nat no) (to_bytes uc)) in UB.
        apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.bytes_at_app asegs) in UB as [UB _].
        unfold zfirstn. unfold to_bytes. rewrite <- firstn_map. exact UB. }
      apply (bytes_at_agree asegs m m' _ _ PFX). eapply agree_sub; [exact AGP|]. intros x Hx. cbv beta in Hx |- *.
      rewrite LP in Hx. left. lia.
    + apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.bytes_at_app asegs). split.
      * rewrite LP. replace (U + Z.of_nat (Z.to_nat no)) with (U + no) by lia. exact QBY'.
      * rewrite LP, LMD.
        assert (SFX : bytes_at asegs m (U + Z.of_nat (Z.to_nat no) + Z.of_nat (Z.to_nat aout)) (to_bytes (zskipn (no + aout) uc))).
        { pose proof UBY as UB. rewrite <- (firstn_skipn (Z.to_nat (no + aout)) (to_bytes uc)) in UB.
          apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Mem.bytes_at_app asegs) in UB as [_ UB].
          rewrite length_firstn, Nat.min_l in UB by (rewrite br_tb_len; lia).
          replace (U + Z.of_nat (Z.to_nat no) + Z.of_nat (Z.to_nat aout)) with (U + Z.of_nat (Z.to_nat (no + aout))) by lia.
          unfold zskipn. unfold to_bytes. rewrite <- skipn_map. exact UB. }
        apply (bytes_at_agree asegs m m' _ _ SFX). eapply agree_sub; [exact AGP|]. intros x Hx. cbv beta in Hx |- *.
        rewrite br_tb_len in Hx. unfold zskipn in Hx. rewrite length_skipn in Hx. right. lia.
  - rewrite WSP, ?ZLI, ?ZLIp, ?ZLIu in CR'.
    assert (MC0 : 0 <= mcost (z_wsize za)) by (cbv - [Z.le]; lia).
    revert CR'. destruct (i_wantsPA_fl Z_NO_FLUSH inp is aout w) eqn:WA; intros CR'; cbv beta iota in CR'.
    + destruct w as [Aw|]; [unfold i_wantsPA_fl in WA; rewrite andb_true_iff in WA; destruct WA as [_ WA]; discriminate WA|].
      clear - CR' MC0. lia.
    + destruct w; clear - CR' MC0; lia.
Qed.

(** statement I (what RtU2J r20's INFLJ binds) is WI's chunk arm *)
Corollary inflate_JdMstmtI_of_RWE :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Twin0S.inflate_JdMstmtRWE step nexit silent MR RT R -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2TwinsS.inflate_JdMstmtI step nexit silent MR RT R.
Proof. intros H. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtU2Twin0S.inflate_JdMstmtI_of_WI step nexit silent MR RT R (inflate_JdMstmtWI_of_RWE H)). Qed.

End Br.
