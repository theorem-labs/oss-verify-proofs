(*               (          ): ZL2W/RtInflBXJK.v from ZL2W/RtInflAXJK.v, stage md5                                  *)
(** * ZL2W.RtInflBXJK — the ASan inflate call's K bridge (g-residue,           ; item (b), text 1 of 3).  NEW.
    F4 r5 (pc-inflate           , U11,           s3: the fake-frame fix): over g-residue's RtM2ZDefsJKB F4 r5
    (5f1d6296; call_contractJ3c: the post floor at the call's RESULT; inflate's charge is the potential's drop alone,
    [cost .. r + ipot is1 <= ipot is]: at AX the window's mcost while none is allocated) and RtInflJSB F4 r1
    (INFJ's post charges [ichg i inp room fl r]):
    - cost [infl_costAX .. r := ichg is iin room fl r], need [infl_cneedAX := icost (rlen iin) room], blocks 1;
    - the model's answer: by ImplJAProofs.JM_reach the result is a leaf of the act [zc_icall], so
      [r = RtMSpec.ic_at is iin room a fl] at a grant [a] that unit-d's premise HA admits ([icall_leaf]);
    - the charge against the potential: the named hypothesis [ICHG] over ic_at, at the rep's IREL2 and window
      agreement (which the ABSTRACT rep gives by [ISRZ]; at AX: isrA, unit-d        s2 (a)) and the grant: the AX
      cost table's (e3 AMEND-6's window term against the window's mcost);
    - the potential [ipot] is a Section variable (the instance's).
    (The r4 draft's Pi-ok / Pi-buf (unit-d's RtIProgA) and N1 / N2 hypotheses went with r5.)
    The r0 text (live 4f9a1a91) follows. *)
(** * r0: ZL2W.RtInflBXJK — the ASan inflate call's K bridge (g-residue,           ; item (b), text 1 of 3).
    [rta_inflate_AXJK]: RtM2ZDefsJKB.rta_inflate_specJK (      's call_contractJ2c .. cf_e2 form) at the AX instance
    (env envAX, link glk2, cost [icost (rlen iin) room], need 1), from the J statement RtInflJSB.inflate_JMstmtA taken
    as the Section hypothesis [INFJ] (ZL2W/RtInflJA proves it: e2 and the item (4) split under IStepE's route (A)),
    by JM_mono, with the glue RtW5AGlueBX (envAXS_w5a, frameAX_w5a at the caller's live list) and RtDinitBXJK's env
    facts (za_env_AX, strm_ok_AX, held_frames_AX), as RtIendBXJK / RtIinitBXJK.
    - the chunks: the stream's owned blocks are distinct and live, so the live list is a permutation of them and a
      rest [base] (RtDendBXJK.perm_split_of_incl); the input's block (in_owned O1 ++ O2) and the output block pq lie
      in [base];
    - the caller-frame fact: the K spec's cf_e2 IS e2's chain premise (GzCallCfB, g-residue       ), passed through;
    - the post: the new owned list is the old rest and the new stream's blocks (the window when the call asks), live
      by the J post's permutation, distinct by the runtime's distinct addresses (ZA_kit.xf_live_nodup); every caller
      byte and every byte of an O1 ++ O2 block lies apart from the call's footprint (the runtime's disjoint live
      blocks, af_live_disj, and the slot's apartness), so frameAX and the keeps follow from the J post's rt_pres_fp.
    The inflate stream rep is ABSTRACT, as in RtIinitBXJK / RtIendBXJK: [isr] / [isown] are Section variables; so is
    the credit bound [icost].  Other named hypotheses: AF, AXF, the glue's (KCS KS KC K5 KSH), ART_fr_held (          ),
    ART_live_place, ART_live_ff_apart, and the instance's stack budget [ZSTK]. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5N_P_Z_infl_defs.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtShomeB RtM2ZDefsB RtM2ZDefs RtM2ZDefsJKB GzCallJB GzCallCfB RtEnvBXLawsJK2
  RtW5AGlueBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtDinitBXJK RtDendBXJK RtInflJSB.
(* F4 r4 (U11) *)
(*              B patch (taint,           s1): GzCallJ3B, the B spec's call kit, not A's GzCallJ3 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require GzCallJ3B.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ITreeLeaf.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IStepE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I4bRun OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5N_P_Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Module ZAK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Module DCX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.
Module DXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDinitBXJK.
Module NXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDendBXJK.
Module IJS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflJSB.
Module LFc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Module JMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Module PIS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IStepE.
Module PGR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Module PZS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Module PZA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Module PSH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.
Module PSS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
Module PIR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I4bRun.
Module SMo := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** ** list and interval facts *)
Lemma cstat_lt : forall a, RI.client_static a -> a < RTA_SEGTOP.
Proof.
  intros a ((lo & hi & Hin & H1 & H2) & _). unfold RI.CLIENT_STATIC in Hin. unfold RTA_SEGTOP. cbn [In] in Hin.
  repeat (destruct Hin as [E | Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma outside_oiv : forall (l : list (Z * Z)) x, (forall p n, In (p, n) l -> x < p \/ p + n <= x) ->
  outside (map IJS.oiv l) x.
Proof.
  induction l as [|[p n] l IH]; intros x H; [exact I|].
  change (outside ((p, p + n) :: map IJS.oiv l) x). cbn [outside]. split.
  - destruct (H p n (or_introl eq_refl)); lia.
  - apply IH. intros p' n' Hin. apply H. right. exact Hin.
Qed.

Lemma aclient_mono : forall L1 L2 F sp a, incl L1 L2 -> RI.aclient L1 F sp a -> RI.aclient L2 F sp a.
Proof.
  intros L1 L2 F sp a I [H|[H|[(p & n & Hin & Hr)|H]]].
  - left. exact H.
  - right; left. exact H.
  - right; right; left. exists p, n. split; [apply I; exact Hin| exact Hr].
  - right; right; right. exact H.
Qed.

Lemma nodup_app_l : forall {A : Type} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l1.
Proof.
  intros A l1 l2 H. induction l1 as [|x l1 IH]; [constructor|].
  cbn [app] in H. apply List.NoDup_cons_iff in H. destruct H as (Hx & H). constructor; [| exact (IH H)].
  intros Hin. apply Hx. apply in_or_app. left. exact Hin.
Qed.

(** ** F4: the AX model call's premises (unit-d's RtIProgA, Section P, word for word): the rep relation with the window
    agreement, and the grant (when the call asks for the window, the answer is a block) *)
Definition irep (i : PGR.istate RMSp.gptr) (x : PZA.istream) (s_z : PZS.inflate_state) : Prop :=
  PIS.IREL2 i x s_z /\ (PGR.ii_w i = None <-> PZS.is_window_blk s_z = None).
Definition iHA (i : PGR.istate RMSp.gptr) (inb : list Z) (ao : Z) (a : option (RMSp.gptr * list Z)) (fl : Z) : Prop :=
  PGR.ii_w i = None -> snd (PSH.inflate_p PSS.ivar_ref None (PGR.ii_x i) (PGR.izc i inb ao) fl) <> None ->
  exists pw jw, a = Some (pw, jw).

(** a model program's reachable Ok leaves (      's W5D/DrvVprLeafA rules, restated here) *)
Lemma tleaf_bind_u11 {A B} (t : itree node A) (f : A -> itree node B) r :
  tleaf (ITree.bind _ t f) r -> exists x, tleaf t x /\ tleaf (f x) r.
Proof.
  induction t as [a|n k IH|k IH]; cbn; intros H.
  - exists a. split; [reflexivity| exact H].
  - destruct H as [rsp H]. destruct (IH rsp H) as (x & Hx & Hf). exists x. split; [exists rsp; exact Hx| exact Hf].
  - destruct H as [bs H]. destruct (IH bs H) as (x & Hx & Hf). exists x. split; [exists bs; exact Hx| exact Hf].
Qed.

Lemma mleaf_bind_u11 {St A B} (c : SMo.M St A) (f : A -> SMo.M St B) s b s' :
  tleaf (SMo.mbind c f s) (Ok (b, s')) -> exists a s1, tleaf (c s) (Ok (a, s1)) /\ tleaf (f a s1) (Ok (b, s')).
Proof.
  unfold SMo.mbind, ebind. intros H. destruct (tleaf_bind_u11 _ _ _ H) as (x & Hx & Hf).
  destruct x as [|[a s1]]; [cbn in Hf; discriminate Hf|]. exists a, s1. split; [exact Hx| exact Hf].
Qed.

Lemma mleaf_ret_u11 {St A} (a : A) (s : St) b s' : tleaf (SMo.mret a s) (Ok (b, s')) -> b = a /\ s' = s.
Proof. unfold SMo.mret. cbn. intros H. inversion H. auto. Qed.

(** inflate's caller pays for the largest window and e2's call (the instance's [icost]) *)
Section InflAXJK.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RI.rt_sig.
Hypothesis AF : RI.art_facts RT.
(** the runtime's live addresses are distinct (the post's NoDup) *)
Hypothesis AXF : ZAK.art_xfacts RT.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
Local Notation rts := (RI.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** the inflate stream rep, abstract (the AX rep, text RtIRepAX, defines it), and the call's credit bound *)
Variable isr : RMP.zIS zA -> mem -> Z -> Prop.
Variable isown : RMP.zIS zA -> list (RMSp.gptr * Z).
Variable icost : Z -> Z -> Z.
(** F4 r4: the call's charge at its result (RtInflJSB F4 r1's [ichg]) *)
Variable ichg : RMP.zIS zA -> list Z -> Z -> Z -> Z * RMP.zIS zA * Z * list Z -> Z.
(** the call at J (ZL2W/RtInflJA) *)
Hypothesis INFJ : IJS.inflate_JMstmtA step nexit silent MR RT cu u2win isr isown icost ichg.

(** F4 r5: the inflate state's charge potential (the spec's, the instance's) *)
Variable ipot : RMP.zIS zA -> Z.
(** the rep gives unit-d's model premises (at AX: isrA i m S is exactly `exists x s_z, zr_iA .. /\ IREL2 i x s_z
    /\ the window agreement`, unit-d        s2 (a)) *)
Hypothesis ISRZ : forall (i : RMP.zIS zA) (m : mem) (S : Z), isr i m S -> exists x s_z, irep i x s_z.
(** the charge against the potential at the model's answer (the AX cost table's: e3 AMEND-6's window term,
    against the window's mcost while none is allocated) *)
Hypothesis ICHG : forall (i : RMP.zIS zA) (x : PZA.istream) (s_z : PZS.inflate_state) (inb : list Z) (ao fl : Z)
    (a : option (RMSp.gptr * list Z)) (rc : Z) (i1 : RMP.zIS zA) (used : Z) (outb : list Z),
  irep i x s_z -> iHA i inb ao a fl -> 0 <= fl <= 6 -> 0 <= ao < 2 ^ 31 -> rlen inb < 2 ^ 31 ->
  Forall (fun v => 0 <= v < 256) inb -> RMSp.ic_at i inb ao a fl = (rc, i1, used, outb) ->
  ichg i inb ao fl (rc, i1, used, outb) + ipot i1
    <= ipot i.

(** the act's leaves: the model's answer at a grant HA admits (at no grant asked and a refused input check, the
    answer does not read the grant, so any block [w0] serves) *)
Lemma icall_leaf : forall (i : RMP.zIS zA) (inb : list Z) (ao fl : Z) (s s' : PRG.PState)
    (r : Z * RMP.zIS zA * Z * list Z) (w0 : RMSp.gptr),
  tleaf (RMP.zc_icall zA i inb ao fl s) (Ok (r, s')) ->
  exists a, r = RMSp.ic_at i inb ao a fl /\ iHA i inb ao a fl.
Proof.
  intros i inb ao fl s s' r w0 H.
  cbv beta iota delta [RMSA.rzc_specA RMP.zc_icall] in H.
  destruct (RMSp.iask i inb ao fl) as [n|] eqn:EA.
  - destruct (mleaf_bind_u11 _ _ _ _ _ H) as (w & s1 & _ & H1). cbv beta in H1.
    destruct (mleaf_bind_u11 _ _ _ _ _ H1) as (wj & s2 & _ & H2). cbv beta in H2.
    apply mleaf_ret_u11 in H2. destruct H2 as (-> & _).
    exists (Some (w, wj)). split; [reflexivity|]. intros _ _. exists w, wj. reflexivity.
  - apply mleaf_ret_u11 in H. destruct H as (-> & _).
    unfold RMSp.iask in EA. destruct (PGR.izc_ok inb ao) eqn:HOK.
    + exists None. split; [reflexivity|]. intros HW HS. exfalso. apply HS.
      cbn [negb] in EA. rewrite HW in EA. cbv beta iota in EA. exact EA.
    + exists (Some (w0, [])). split.
      * (* reduce the input check first: conversion must never compare the two grant branches (the inflate model) *)
        unfold RMSp.ic_at, PIR.zstep. rewrite HOK. cbn [negb]. reflexivity.
      * intros _ _. exists w0, []. reflexivity.
Qed.

(** RtW5AGlueBX's instance facts (       confirms each at RTBA) *)
Hypothesis KCS : forall a, rt_cstatic a -> RI.client_static a.
Hypothesis KS : forall (Σ Σ' : rts) (m m' : mem) x,
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  RI.rt_frames RT Σ' = RI.rt_frames RT Σ -> RI.rt_sp0 RT Σ' = RI.rt_sp0 RT Σ -> RI.rt_vsh RT Σ' = RI.rt_vsh RT Σ ->
  ((RI.rt_sp0 RT Σ - RI.STACK_WIN <= x < RI.USTACK_TOP)
   \/ (exists p n, In (p, n) (RI.rt_live RT Σ) /\ In (p, n) (RI.rt_live RT Σ') /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Hypothesis KC : forall (Σ Σ' : rts) (m m' : mem) f a,
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  RI.rt_frames RT Σ = [(f, 5%nat)] -> RI.rt_frames RT Σ' = RI.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> RI.rt_frames RT Σ' = RI.rt_frames RT Σ -> RI.rt_sp0 RT Σ' = RI.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), RI.ART RT Σ m -> sha_consts m.
(** the frames fact, in the held form (              s2: at RTC the A frames are fixed by memory only up to
    order, so ART_fr_det fails there; this weaker form is all held_frames_AX needs) and RtEnvBXLawsJK's two
    placement facts *)
Hypothesis ART_fr_held : forall (Σ Σ' : rts) (m : mem) (f : Z), RI.ART RT Σ m -> RI.ART RT Σ' m ->
  RI.rt_frames RT Σ' = [(f, 5%nat)] -> RI.rt_frames RT Σ = [(f, 5%nat)].
Hypothesis ART_live_place : forall Σ m p n, RI.ART RT Σ m -> In (p, n) (RI.rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= RI.rt_sp0 RT Σ - STACK_WIN_X /\ apart_shA (p, p + n).
(** the instance's stack budget for inflate (e2's za_env) *)
Variable zstk : RtM2ZDefs.rt_zcallee -> Z.
Hypothesis ZSTK : ZI.ZA_STACK <= zstk RtM2ZDefs.ZInflate.

(** F4 r4: the call is charged what it spent (INFJ's [ichg] at its result); it needs the entry bound [icost] *)
Definition infl_costAX (O1 O2 : list (RMSp.gptr * Z)) (pq : RMSp.gptr) (kq : Z) (is : RMP.zIS zA) (S P Q room fl : Z)
    (iin : list Z) (p1 p2 : list byte) (r : Z * RMP.zIS zA * Z * list Z) : Z := ichg is iin room fl r.
Definition infl_cneedAX (O1 O2 : list (RMSp.gptr * Z)) (pq : RMSp.gptr) (kq : Z) (is : RMP.zIS zA) (S P Q room fl : Z)
    (iin : list Z) (p1 p2 : list byte) : Z := icost (rlen iin) room.
(** the call allocates at most one block, the window *)
Definition infl_needAX (O1 O2 : list (RMSp.gptr * Z)) (pq : RMSp.gptr) (kq : Z) (is : RMP.zIS zA) (S P Q room fl : Z)
    (iin : list Z) (p1 p2 : list byte) : Z := 1.

Local Notation envX := (envAX (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glXP := (envAXS (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := PRG.PState) RT RMSp.gaddr (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT)
                          (RI.rt_sp0 RT) (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation ffheldX := (ffheldAX (St := PRG.PState) rts (RI.ART RT) (RI.rt_frames RT) rt_flag5).

(** RtDinitBXJK's held_frames_AX / strm_ok_AX, over ART_fr_held in place of ART_fr_det *)
Lemma held_frames_AXh : forall (Σ : rts) (c : rcX) (s : PRG.PState) (m : mem) (A n : Z),
  RI.ART RT Σ m -> RtShomeB.shome (ffrAX (St := PRG.PState)) ffheldX c s m A n ->
  RI.rt_frames RT Σ = [(rcX_ff c, 5%nat)].
Proof.
  intros Σ c s m A n AR (FF & (EF & _) & (EF' & Σ0 & AR0 & FR0 & _) & _ & _). subst FF.
  exact (ART_fr_held Σ Σ0 m _ AR AR0 FR0).
Qed.

Lemma strm_ok_AXh : forall (Σ : rts) (c : rcX) (s : PRG.PState) (m : mem) (S : Z),
  RI.ART RT Σ m -> RtShomeB.shome (ffrAX (St := PRG.PState)) ffheldX c s m S 112 ->
  S mod 8 = 0 -> acc psegs m S 112 -> ZI.strm_ok RT Σ m S.
Proof.
  intros Σ c s m S AR H S8 ACC. pose proof (held_frames_AXh Σ c s m S 112 AR H) as FR.
  destruct H as (FF & (EF & _) & _ & L1 & L2). subst FF.
  unfold ZI.strm_ok, ZI.ZS_SIZEOF. split; [exact S8|]. split; [| exact ACC].
  exists (rcX_ff c), 5%nat. rewrite FR. split; [left; reflexivity|].
  unfold RI.fs_size, rta_ff_size in *. change (Z.shiftl 64 (Z.of_nat 5)) with 2048. lia.
Qed.

(** two distinct live blocks are apart *)
Lemma live_blk_disj : forall (Σ : rts) (m : mem) p1 n1 p2 n2, RI.ART RT Σ m ->
  In (p1, n1) (RI.rt_live RT Σ) -> In (p2, n2) (RI.rt_live RT Σ) -> (p1, n1) <> (p2, n2) ->
  p1 + n1 <= p2 \/ p2 + n2 <= p1.
Proof.
  intros Σ m p1 n1 p2 n2 AR H1 H2 NE.
  destruct (in_split _ _ H1) as (l1 & l2 & E).
  apply (RI.af_live_disj RT AF Σ m p1 n1 p2 n2 l1 l2 AR E).
  rewrite E in H2. apply in_app_or in H2. apply in_or_app.
  destruct H2 as [H|[H|H]]; [left; exact H| exfalso; apply NE; exact H| right; exact H].
Qed.

(** a caller byte (W5A's aclient at the caller's own blocks) lies apart from every other live block *)
Lemma client_out_blk : forall (Σ : rts) (m : mem) (c : rcX) (sp a p n : Z),
  RI.ART RT Σ m -> RI.rt_frames RT Σ = [(rcX_ff c, 5%nat)] ->
  RI.rt_sp0 RT Σ - STACK_WIN_X <= sp -> incl (rcX_live c) (RI.rt_live RT Σ) ->
  In (p, n) (RI.rt_live RT Σ) -> ~ In (p, n) (rcX_live c) ->
  RI.aclient (rcX_live c) (RI.rt_frames RT Σ) sp a -> a < p \/ p + n <= a.
Proof.
  intros Σ m c sp a p n AR FR SPL IL Hp Hn HC.
  destruct (ART_live_place Σ m p n AR Hp) as (PL1 & PL2 & _).
  assert (FS5 : RI.fs_size 5 = 2048) by reflexivity.
  destruct HC as [(H1 & _)|[HS|[(p' & n' & Hin & Hr)|[(f & k & Hf & Hr)|(f & k & Hf & Hr)]]]].
  - right. lia.
  - left. pose proof (cstat_lt a HS). lia.
  - assert (NE : (p, n) <> (p', n')) by (intros E; apply Hn; rewrite E; exact Hin).
    destruct (live_blk_disj Σ m p n p' n' AR Hp (IL _ Hin) NE); lia.
  - (* the frames are apart from the live blocks (af_frames_range, as               's RtDeflBXJK) *)
    pose proof (RI.af_frames_range RT AF Σ m f k AR Hf) as (_ & _ & _ & FL). pose proof (FL p n Hp) as H.
    rewrite FR in Hf. destruct Hf as [E|[]]. injection E as <- <-. rewrite FS5 in Hr, H. lia.
  - pose proof (proj1 (RI.af_fshadow_apart RT AF Σ m f k AR Hf) p n Hp) as H.
    rewrite FR in Hf. destruct Hf as [E|[]]. injection E as <- <-. lia.
Qed.

Theorem rta_inflate_AXJK :
  @RtM2ZDefsJKB.rta_inflate_specJK step nexit silent MR RT PRG.PState RMSp.gptr rcX zA RMSp.gaddr
    envX (frameAX (St := PRG.PState)) (clientAX (St := PRG.PState)) zstk isr isown glk2X infl_costAX infl_cneedAX
    infl_needAX (ffrAX (St := PRG.PState)) ffheldX ipot.
Proof using CE__ AR__ step nexit silent MR RT AF AXF cu u2win rt_slot5 rt_cstatic rt_flag5 rt_allowB isr isown icost ichg INFJ ipot ISRZ ICHG KCS KS KC K5 KSH ART_fr_held ART_live_place zstk ZSTK.
  unfold RtM2ZDefsJKB.rta_inflate_specJK, GzCallJ3B.call_contractJ3c.
  intros kcr rrm O1 O2 pq kq is S P Q room fl iin p1 p2 COST NEED.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE CF LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  destruct PRE as (-> & -> & ISR & PUB & BYT & FIN & INP & PQ1 & PQ2 & WRQ & S0 & RIN & RRM & RFL & P0 & PB & Q0 & QB
                   & INP0 & (CLI & S8) & HOME & ACC & ACCP & ACCQ & WRPQ).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
  pose proof (held_frames_AXh Σ c s m S 112 ART0 HOME) as FR1.
  pose proof (DXJ.za_env_AX RMSp.gaddr RT AF rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m _ sp tp lo GLX CE1
                ltac:(pose proof ZSTK; lia) SPA FR1) as ZAE.
  pose proof (strm_ok_AXh Σ c s m S ART0 HOME S8 ACC) as STR.
  assert (TPE : tp = Z_to_bv 64 DDF.TP_A) by (rewrite ETP; reflexivity).
  assert (SL : RTA_SEGTOP <= S) by (pose proof DXJ.seg_le_shtop as SQ; destruct FFR as [(F1 & _)| F2]; lia).
  assert (SPL : RI.rt_sp0 RT Σ - STACK_WIN_X <= bv_unsigned sp) by lia.
  assert (ING : In (rcX_ff c, 5%nat) (RI.rt_frames RT Σ)) by (rewrite FR1; left; reflexivity).
  assert (FS5 : RI.fs_size 5 = 2048) by reflexivity.
  pose proof (proj2 (proj2 (proj2 (RI.af_frames_range RT AF Σ m (rcX_ff c) 5%nat ART0 ING)))) as FLA.
  rewrite FS5 in FLA.
  (* the stream's chunks, distinct and live; the rest [base] *)
  set (Ob := O1 ++ (pq, kq) :: O2) in *.
  rewrite map_app in ND, INCL.
  set (ch := map (oblk RMSp.gaddr) (isown is)) in *.
  rewrite DXJ.fp_of_app in APO. apply Forall_app in APO. destruct APO as (APO & _).
  assert (NDL : List.NoDup (RI.rt_live RT Σ)).
  { apply DXJ.nodup_of_fst. intros l1 p n l2 E. exact (@ZAK.xf_live_nodup RT AXF Σ m l1 p n l2 ART0 E). }
  assert (ICH : incl ch (RI.rt_live RT Σ)).
  { intros x Hx. apply INCL. apply in_or_app. left. apply in_or_app. right. exact Hx. }
  assert (ICL : incl (rcX_live c) (RI.rt_live RT Σ)).
  { intros x Hx. apply INCL. apply in_or_app. right. exact Hx. }
  destruct (NXJ.perm_split_of_incl ch (RI.rt_live RT Σ) (NXJ.nodup_mid _ _ _ ND) NDL ICH) as (base & LVP).
  pose proof (Permutation_NoDup LVP NDL) as NDCB.
  assert (INB : forall x, In x (map (oblk RMSp.gaddr) Ob ++ rcX_live c) -> In x base).
  { intros x Hx. assert (Hl : In x (RI.rt_live RT Σ)).
    { apply INCL. apply in_app_iff in Hx. apply in_app_iff. destruct Hx as [H|H]; [left; apply in_or_app; left; exact H| right; exact H]. }
    pose proof (Permutation_in _ LVP Hl) as H. apply in_app_iff in H. destruct H as [H|H]; [| exact H].
    exfalso. exact (NXJ.nodup_mid_disj _ _ _ x ND H Hx). }
  assert (IBS : forall x, In x base -> In x (RI.rt_live RT Σ)).
  { intros x Hx. apply (Permutation_in _ (Permutation_sym LVP)). apply in_or_app. right. exact Hx. }
  assert (O12B : forall q, In q (O1 ++ O2) -> In (oblk RMSp.gaddr q) base).
  { intros q Hq. apply INB. apply in_or_app. left. apply in_map. unfold Ob.
    apply in_app_or in Hq. apply in_or_app. destruct Hq as [H|H]; [left; exact H| right; right; exact H]. }
  assert (PQB : In (RMSp.gaddr pq, kq) base).
  { change (In (oblk RMSp.gaddr (pq, kq)) base). apply INB. apply in_or_app. left.
    apply (in_map (oblk RMSp.gaddr) Ob (pq, kq)). unfold Ob. apply in_or_app. right. left. reflexivity. }
  assert (SEGP : forall p n, In (p, n) base -> RTA_SEGTOP <= p).
  { intros p n H. destruct (ART_live_place Σ m p n ART0 (IBS _ H)) as (A1 & _). exact A1. }
  assert (SEGPOS : 0 < RTA_SEGTOP) by (unfold RTA_SEGTOP; lia).
  (* the owned blocks' distinctness: the output block apart from O1 ++ O2, and from the caller's and the stream's *)
  assert (NDOb : List.NoDup (map (oblk RMSp.gaddr) Ob)) by exact (nodup_app_l _ _ (nodup_app_l _ _ ND)).
  assert (NPQO : forall q, In q (O1 ++ O2) -> oblk RMSp.gaddr q <> (RMSp.gaddr pq, kq)).
  { intros q Hq E. unfold Ob in NDOb. rewrite map_app in NDOb. cbn [map] in NDOb.
    apply (List.NoDup_remove_2 _ _ _ NDOb). change (oblk RMSp.gaddr (pq, kq)) with (RMSp.gaddr pq, kq).
    rewrite <- E. rewrite <- map_app. apply in_map. exact Hq. }
  assert (NPQ : ~ In (RMSp.gaddr pq, kq) (rcX_live c)).
  { intros H. assert (Hm : In (RMSp.gaddr pq, kq) (map (oblk RMSp.gaddr) Ob ++ ch)).
    { change (In (oblk RMSp.gaddr (pq, kq)) (map (oblk RMSp.gaddr) Ob ++ ch)).
      apply in_or_app. left. apply (in_map (oblk RMSp.gaddr) Ob (pq, kq)). unfold Ob. apply in_or_app. right. left. reflexivity. }
    exact (NXJ.nodup_app_disj _ _ _ ND Hm H). }
  assert (NCH : forall p n, In (p, n) ch -> ~ In (p, n) (rcX_live c)).
  { intros p n Hc H. assert (Hm : In (p, n) (map (oblk RMSp.gaddr) Ob ++ ch)) by (apply in_or_app; right; exact Hc).
    exact (NXJ.nodup_app_disj _ _ _ ND Hm H). }
  (* e2's input and output placement *)
  assert (INPJ : P = 0 /\ iin = [] \/ 0 < P /\ ZI.in_chunk base P (rlen iin)).
  { destruct iin as [|x iin'].
    - destruct (INP0 eq_refl) as [EP | ((q & k & Hq & H1 & H2) & _)].
      + left. split; [exact EP| reflexivity].
      + right. pose proof (O12B (q, k) Hq) as Hb. change (oblk RMSp.gaddr (q, k)) with (RMSp.gaddr q, k) in Hb.
        pose proof (SEGP _ _ Hb) as L1.
        split; [lia|]. exists (RMSp.gaddr q), k. split; [exact Hb| unfold rlen in *; cbn [length Z.of_nat] in *; lia].
    - destruct INP as [E | ((q & k & Hq & H1 & H2) & _)]; [discriminate E|].
      pose proof (O12B (q, k) Hq) as Hb. change (oblk RMSp.gaddr (q, k)) with (RMSp.gaddr q, k) in Hb.
      pose proof (SEGP _ _ Hb) as L1.
      right. split; [lia|]. exists (RMSp.gaddr q), k. split; [exact Hb| lia]. }
  assert (INQ : ZI.in_chunk base Q room) by (exists (RMSp.gaddr pq), kq; split; [exact PQB| lia]).
  assert (QSEG : RTA_SEGTOP <= Q) by (pose proof (SEGP _ _ PQB); lia).
  assert (QPOS : 0 < Q) by lia.
  assert (SEPJ : Q + room <= P \/ P + rlen iin <= Q).
  { destruct iin as [|x iin'].
    - destruct (INP0 eq_refl) as [EP | (_ & H)]; unfold rlen in *; cbn [length Z.of_nat] in *; lia.
    - destruct INP as [E | (_ & H)]; [discriminate E| lia]. }
  assert (LIVB : Z.of_nat (length (RI.rt_live RT Σ)) + 1 <= RI.LIVE_MAX) by (unfold infl_needAX in NEED; lia).
  assert (CRED : icost (rlen iin) room <= RI.rt_credit RT Σ) by (unfold infl_cneedAX in COST; lia).
  (* the call at J *)
  (* F4 r4: the post also says the result is a leaf of the act (the model's answer) *)
  eapply JM_mono.
  { apply (JMP.JM_reach step nexit silent MR RT).
    exact (INFJ fl Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 F fc m S P Q room base is iin p1 p2 lo s RFL eq_refl eq_refl TPE FRM0 PUB ISR LVP STR
             ZAE CF BYT FIN INPJ WRQ QPOS INQ SEPJ (proj2 RIN) RRM LIVB CRED). }
  intros [[[rc is1] used] outb] s' Σ' ms' (POST & LEAF).
  (* F4 r4: the model's answer, the rep's premises, and the five F4 post facts *)
  destruct (icall_leaf is iin room fl s s' (rc, is1, used, outb) pq LEAF) as (ga & EA & HGRANT).
  destruct (ISRZ is m S ISR) as (xz & s_z & IR).
  unfold IJS.inflJ_post in POST. cbv beta iota in POST.
  destruct POST as ((m' & RET & AFT & PRES & ISR' & (p1' & p2' & PUB') & (jj & CB112) & BYQ) & FOUT & LVP' & EFR & ESP
                    & EVS & ECR & RC & US & OB & TIN & TOUT).
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & WM & STK').
  assert (IBS' : forall x, In x base -> In x (RI.rt_live RT Σ')).
  { intros x Hx. apply (Permutation_in _ (Permutation_sym LVP')). apply in_or_app. right. exact Hx. }
  (* the call's footprint, at the pre's chunks *)
  set (FP := [(S, S + 112); (Q, Q + room)] ++ map IJS.oiv ch).
  (* a byte of a [base] block but the output's lies outside it *)
  assert (OUTB : forall p n x, In (p, n) base -> (p, n) <> (RMSp.gaddr pq, kq) -> p <= x < p + n -> outside FP x).
  { intros p n x Hb NE Hx. unfold FP. cbn [app outside].
    pose proof (IBS _ Hb) as Hl.
    split; [pose proof (FLA p n Hl); unfold rta_ff_size in *; lia|].
    split; [destruct (live_blk_disj Σ m p n (RMSp.gaddr pq) kq ART0 Hl (IBS _ PQB) NE); lia|].
    apply outside_oiv. intros p' n' Hc.
    assert (NE' : (p, n) <> (p', n')).
    { intros E. rewrite E in Hb. exact (NXJ.nodup_app_disj _ _ _ NDCB Hc Hb). }
    destruct (live_blk_disj Σ m p n p' n' ART0 Hl (ICH _ Hc) NE'); lia. }
  (* a caller byte outside the stream's 112 bytes lies outside it *)
  assert (FPOUT : forall x, RI.aclient (rcX_live c) (RI.rt_frames RT Σ) (bv_unsigned sp) x -> outside [(S, S + 112)] x ->
                  outside FP x).
  { intros x HC Ho. unfold FP. cbn [app outside] in Ho |- *. destruct Ho as (Ho & _). split; [exact Ho|]. split.
    - pose proof (client_out_blk Σ m c (bv_unsigned sp) x (RMSp.gaddr pq) kq ART0 FR1 SPL ICL (IBS _ PQB) NPQ HC) as H.
      lia.
    - apply outside_oiv. intros p n Hpn.
      exact (client_out_blk Σ m c (bv_unsigned sp) x p n ART0 FR1 SPL ICL (ICH _ Hpn) (NCH _ _ Hpn) HC). }
  (* an image byte below the segment top lies outside it *)
  assert (FPLOW : forall x, x < RTA_SEGTOP -> outside FP x).
  { intros x Hx. unfold FP. cbn [app outside]. split; [lia|]. split; [lia|].
    apply outside_oiv. intros p n Hc. destruct (ART_live_place Σ m p n ART0 (ICH _ Hc)) as (L1 & _). lia. }
  assert (LIB' : LLA.LIB_A m').
  { apply (LLA.LIB_A_loc m m' LIBm). intros a Ha. apply (PRES a).
    - right; left. exact (proj1 (DCX.LIB_img _ Ha)).
    - apply FPLOW. exact (proj2 (LIB_FP_mid _ Ha)). }
  (* the post's env at the new owned list: the old rest and the new stream's blocks *)
  assert (NDL' : List.NoDup (RI.rt_live RT Σ')).
  { apply DXJ.nodup_of_fst. intros l1 p n l2 E. exact (@ZAK.xf_live_nodup RT AXF Σ' m' l1 p n l2 ART' E). }
  assert (ENVS' : glXP Σ' c s' m' (Ob ++ isown is1) sp tp lo).
  { apply (GLU.envAXS_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s' m m'
             (Ob ++ isown is) (Ob ++ isown is1) sp tp lo Σ Σ' GLX ART' MI' STK' EFR ESP EVS).
    - intros x Hx. rewrite map_app in Hx. apply (Permutation_in _ (Permutation_sym LVP')). apply in_app_iff in Hx.
      apply in_or_app. destruct Hx as [Hx|Hx]; [apply in_app_iff in Hx; destruct Hx as [Hx|Hx]|].
      + right. apply INB. apply in_or_app. left. exact Hx.
      + left. exact Hx.
      + right. apply INB. apply in_or_app. right. exact Hx.
    - rewrite map_app. apply (DXJ.nodup_ins (map (oblk RMSp.gaddr) Ob) (map (oblk RMSp.gaddr) (isown is1)) (rcX_live c) base
                               (Permutation_NoDup LVP' NDL')).
      + exact (NXJ.nodup_drop_mid _ _ _ ND).
      + intros x Hx. apply INB. exact Hx.
    - rewrite DXJ.fp_of_app. apply Forall_app. split; [exact APO|].
      apply Forall_forall. intros x Hx. unfold fp_of in Hx. apply in_map_iff in Hx. destruct Hx as (q & <- & Hq).
      assert (Hl : In (RMSp.gaddr (fst q), snd q) (RI.rt_live RT Σ')).
      { apply (Permutation_in _ (Permutation_sym LVP')). apply in_or_app. left. apply in_map_iff. exists q.
        split; [reflexivity| exact Hq]. }
      destruct (ART_live_place Σ' m' _ _ ART' Hl) as (_ & _ & HA). exact HA.
    - exact LIB'. }
  assert (FRAME : frameAX (St := PRG.PState) c s s' m m' sp [(S, S + 112)]).
  { apply (GLU.frameAX_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m m'
             (Ob ++ isown is) sp tp lo Σ Σ' [(S, S + 112)] (rcX_live c) GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. exact Hx.
    - exact ICL.
    - intros x Hx. apply IBS'. apply INB. apply in_or_app. right. exact Hx.
    - intros a HC Ho. exact (PRES a (aclient_mono _ _ _ _ _ ICL HC) (FPOUT _ HC Ho)).
    - intros a HC Ho W. unfold wview in *. rewrite (PRES a (aclient_mono _ _ _ _ _ ICL HC) (FPOUT _ HC Ho)). exact W. }
  (* the input range and the blocks of O1 ++ O2 are kept *)
  assert (KEEP : keeps psegs ((P, P + rlen iin) :: fp_of RMSp.gaddr (O1 ++ O2)) m m').
  { intros xw Hx.
    assert (HQ : exists q, In q (O1 ++ O2) /\ RMSp.gaddr (fst q) <= bv_unsigned xw < RMSp.gaddr (fst q) + snd q).
    { destruct (Z_le_gt_dec P (bv_unsigned xw)) as [L1|L1]; [destruct (Z_lt_ge_dec (bv_unsigned xw) (P + rlen iin)) as [L2|L2]|].
      - destruct iin as [|x iin']; [unfold rlen in L2; cbn [length Z.of_nat] in L2; lia|].
        destruct INP as [E | ((q & k & Hq & H1 & H2) & _)]; [discriminate E|].
        exists (q, k). split; [exact Hq| cbn [fst snd]; lia].
      - assert (NO : ~ outside (fp_of RMSp.gaddr (O1 ++ O2)) (bv_unsigned xw)).
        { intros Ho. apply Hx. cbn [outside]. split; [lia| exact Ho]. }
        destruct (DXJ.fp_in_A RMSp.gaddr (O1 ++ O2) (bv_unsigned xw) NO) as (q & Hq & Hr).
        exists q. split; [exact Hq| exact Hr].
      - assert (NO : ~ outside (fp_of RMSp.gaddr (O1 ++ O2)) (bv_unsigned xw)).
        { intros Ho. apply Hx. cbn [outside]. split; [lia| exact Ho]. }
        destruct (DXJ.fp_in_A RMSp.gaddr (O1 ++ O2) (bv_unsigned xw) NO) as (q & Hq & Hr).
        exists q. split; [exact Hq| exact Hr]. }
    destruct HQ as (q & Hq & Hr).
    pose proof (O12B q Hq) as Hb. change (oblk RMSp.gaddr q) with (RMSp.gaddr (fst q), snd q) in Hb.
    assert (EQ : m' xw = m xw).
    { apply (PRES xw).
      - right; right; left. exists (RMSp.gaddr (fst q)), (snd q). split; [exact (IBS _ Hb)| exact Hr].
      - exact (OUTB _ _ _ Hb (NPQO q Hq) Hr). }
    split; [exact EQ|]. intros W. unfold wview in *. rewrite EQ. exact W. }
  (* F4 r5: the post's charge fact, here so the lia steps above do not see it *)
  pose proof (ICHG is xz s_z iin room fl ga rc is1 used outb IR HGRANT RFL RRM (proj2 RIN) FIN (eq_sym EA)) as CHG.
  unfold GzCallJ3B.gz_postJ3, gz_post. cbn [ms_mem fst snd].
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact (LFc.fc_ok fc')|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    cbv beta iota.
    split; [reflexivity|]. split; [exact RC|]. split; [exact ISR'|]. split; [exact TIN|]. split; [exact TOUT|].
    split; [exists p1', p2'; exact PUB'|]. split; [exact BYQ|]. split; [exact FOUT|]. split; [exact US|].
    split; [exact OB|]. split; [exists jj; exact CB112|].
    split; [destruct WRPQ as (W1 & W2 & W3); split; [exact W1|]; split; [exact W2|]; intros i Hi; apply WM;
            exact (W3 i Hi)|].
    (* F4 r5: the charge against the potential *)
    unfold infl_costAX. exact CHG.
  - split; [split; [exact ENVS'| split]|].
    + unfold infl_costAX. lia.
    + (* RM1 names the owned list unfolded (set did not fold it there) *)
      unfold Ob. rewrite (Permutation_length LVP'). pose proof (Permutation_length LVP) as LL. rewrite length_app in LL.
      (* one location at a time: a multi-location [rewrite !] stops when one location runs out *)
      rewrite !length_app in RM1. rewrite !length_app. unfold ch in LL. rewrite !length_map in *.
      (*              B patch: the goal keeps the projection (rc, is1, used, outb).1.1.2; reduce it for lia *)
      cbn [fst snd] in *. lia.
    + rewrite <- CE1. unfold RI.rt_ceil. rewrite EVS. reflexivity.
Qed.
End InflAXJK.
