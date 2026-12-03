(*                      (MokTopA deflate arms, DEV): want_def on        's kit (MokPrimA r2 API: DB with a frame fact)
   at          's concrete CAPS (MokCapsA), shared by the deflate arms 3-13: from DB (c + 5) at the frame CAPS Xdrv,
   want_def ends in DB (c + 1) when it hands back a stream and in DB c when it does not, at the frame CAPS Xdrv /\ WD w
   (the stream sits in its slot, kind K_DEF) /\ TB (the tick bound 0 <= d_alloc_n <= 2^31 - 60).
   - a found stream: dsl_hget's record is its slot's (hscan_kind);
   - a new one: new_stream (MokRunB's zalloc_G, kinc 0), five choices (VM-private), deflateInit2 through zliftD with
     the frame "the new stream's grants are pending" (capsp Xdrv (def_blks ds)), the note, then dsl_hput of the library
     stream, which adopts them (PUT-LIB);
   - FLP / ZLA / HPL are lemmas here:        's flaws_capsp, zlift_DBR split on the pinned run, hput_lib_caps_DB.
   Section hypotheses: the kit's IO_RULE / AMALLOC_RULE / OWNA_so / REPLAY_RULE, MokCapsA's five laws (CAPS_VM,
   SET_LAW, CLR_LAW, ZLIFT_LAW, ARENA_LAW) and INIT_DEF (deflateInit2's run at a CAPS / HR state: LOGOK, and the
   pending frame of its answer;        's MokDefCapsA.init_def_A proves it under REQ_ROOM). r3. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokPrimA MokCapsA MokCapsKitA MokPutLibA MokDefLogA MokRunB MokTickA MokTickKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZHooksD ZArmsD ZArmsGen DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLiftFacts.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma hscan_kind : forall L k i start kind (hs : list (handle zobj)) slot,
  hscan L k i start kind hs = Some slot -> h_kind (nthN slot hs h_empty) = kind.
Proof.
  intros L k. induction k as [|k IH]; intros i start kind hs slot E; cbn [hscan] in E; [discriminate E|].
  destruct (Z.eqb_spec (h_kind (nthN ((start + i) mod DSL_HANDLES L)%N hs h_empty)) kind) as [Ek|_].
  - injection E as <-. exact Ek.
  - exact (IH _ _ _ _ _ E).
Qed.

(** what want_def answers: its stream, in its slot *)
Definition WD (w : option defh) (d : dstate aptr zt zobj) : Prop :=
  match w with
  | Some (slot, hn, z, ds) => nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |}
  | None => True
  end.

(** deflateInit2's answer: its pending frame (a stream at Z_OK, meeting OI_D, its grants pending) or CAPS *)
Definition IDF (Xdrv : list (aptr * Z)) (a : option deflate_state * ZRet) (d : dstate aptr zt zobj) : Prop :=
  match fst a with
  | Some ds => zr_rc (snd a) = Z_OK /\ OIdef.OI_D (ZO_def (zr_strm (snd a)) ds)
               /\ D17b.ASU.MokA.MokCapsA.capsp Xdrv (LibInvD.def_blks ds) d
  | None => D17b.ASU.MokA.MokCapsA.CAPS Xdrv d
  end.

Section WantD2.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.

  #[local] Notation DS := (dstate aptr zt zobj).
  #[local] Notation MD := (DslMonad.MD PStateA aptr zt zobj).
  #[local] Notation dspecT := (D17b.ASU.MokA.MokLogicA.dspecT NMAX).
  #[local] Notation DINV := (D17b.ASU.MokA.MokLogicA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=zt) (Hd:=zobj)).
  #[local] Notation DB := (D17b.ASU.MokA.MokPrimA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation VMP := (D17b.ASU.MokA.MokPrimA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).
  #[local] Notation CAPS := D17b.ASU.MokA.MokCapsA.CAPS.
  #[local] Notation capsp := D17b.ASU.MokA.MokCapsA.capsp.
  #[local] Notation flaws := (D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK).
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation KILLD := (z_killD (zkillD_def DMAL afreeD) (zkillD_inf DMAL afreeD)).

  Hypothesis IOR : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  (** r2: MokCapsA's five laws (       's kit r4 gives flaws at a pending list and PUT-LIB from them) *)
  Hypothesis CVM : D17b.ASU.MokA.MokCapsA.CAPS_VM.
  Hypothesis CSET : D17b.ASU.MokA.MokCapsA.SET_LAW.
  Hypothesis CCLR : D17b.ASU.MokA.MokCapsA.CLR_LAW.
  Hypothesis CZL : D17b.ASU.MokA.MokCapsA.ZLIFT_LAW.
  Hypothesis CAR : D17b.ASU.MokA.MokCapsA.ARENA_LAW REQOK.
  Lemma FLP : forall Xdrv P, (length P <= 10)%nat -> flaws Xdrv (capsp Xdrv P).
  Proof. intros Xdrv P HP. eapply D17b.ASU.MokA.MokCapsKitA.flaws_capsp; eassumption. Qed.
  (** K1: zliftD with the answer in the budget and the frame *)
  Hypothesis RPR : D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  (** r1: K1 from the kit r3's zlift_DBR, the budget left read off the run's answer: the run at the pinned state d0 is
      determined, so split on it before the call *)
  Lemma ZLA : forall A0 req garb (m : zhooks zghost -> SM zghost A0) Xdrv kb c n d0 (Pd : Prop) (N : A0 -> Z)
                          (F' : A0 -> DS -> Prop), 0 <= c ->
    (Pd -> forall a g, m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (zg_log g)) /\ 0 <= N a /\ D17b.ASU.MokA.MokLogicA.nlarge (rev (zg_log g)) + N a <= n
       /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (zg_log g)) -> F' a (D17b.ASU.MokA.MokPrimA.rplay d0 (rev (zg_log g)) ps (zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (ZHooksD.zliftD (T:=zt) (H:=zobj) DMAL afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb (c + N a) (F' a)).
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd N F' Hc HL.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => Pd /\ (d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC));
      [| intros d s mo RNG A k HP; split; [exact (proj1 (proj2 HP))| exact HP]| intros x d s mo RNG A k H0; exact H0].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_pre. intros HP.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a0 g0]|bs k0|code|k0] eqn:E.
    - destruct (HL HP a0 g0 eq_refl) as (HLo & HN & Hn & HF).
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   (c + N a0) (n - N a0) d0 Pd (fun a d => a = a0 /\ F' a d)); [lia|]| |].
      + intros HP' a g E'. rewrite E in E'. injection E' as <- <-.
        split; [exact HLo| split; [lia| intros ps Hlen; split; [reflexivity| exact (HF ps Hlen)]]].
      + intros d s mo RNG A k (Hd & HP' & HD & H1 & H2). split; [exact Hd| split; [exact HP'| split; [exact HD| split; lia]]].
      + intros a d s mo RNG A k (HD & (-> & Hf) & H1 & H2). split; [exact HD| split; [exact Hf| split; assumption]].
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   c n d0 Pd (fun _ _ => False)); [exact Hc|]| |].
      + intros HP' a g E'. rewrite E in E'. discriminate E'.
      + intros d s mo RNG A k HP'. exact HP'.
      + intros a d s mo RNG A k (_ & [] & _).
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   c n d0 Pd (fun _ _ => False)); [exact Hc|]| |].
      + intros HP' a g E'. rewrite E in E'. discriminate E'.
      + intros d s mo RNG A k HP'. exact HP'.
      + intros a d s mo RNG A k (_ & [] & _).
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   c n d0 Pd (fun _ _ => False)); [exact Hc|]| |].
      + intros HP' a g E'. rewrite E in E'. discriminate E'.
      + intros d s mo RNG A k HP'. exact HP'.
      + intros a d s mo RNG A k (_ & [] & _).
  Qed.
  (** K3: the put of a library object adopts its pending grants (       's D17b.ASU.MokA.MokPutLibA.hput_lib_caps_DB) *)
  Lemma HPL : forall kind o n Xdrv kb c P, 0 <= c -> kind <> 0 -> D17b.ASU.MokA.MokPrimA.libp (Some o) = true -> OIdef.OI_D o ->
    Permutation (LibInvD.obj_blks (Some o)) P ->
    dspecT (DB Xdrv kb c (capsp Xdrv P)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput Lz KILLD kind (Some o) n)
           (fun slot => DB Xdrv kb c (fun d => CAPS Xdrv d
                                    /\ nthN slot (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |})).
  Proof. intros kind o n Xdrv kb c P Hc Hk Hl Ho Hp. eapply D17b.ASU.MokA.MokPutLibA.hput_lib_caps_DB; eassumption. Qed.
  (** deflateInit2's run at a CAPS state *)
  Hypothesis INIT_DEF : forall Xdrv (d : DS) lvl wb ml st a g, CAPS Xdrv d -> D17b.ASU.MokA.MokPrimA.HR d ->
    deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st
      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g))
    /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (zg_log g)) -> IDF Xdrv a (D17b.ASU.MokA.MokPrimA.rplay d (rev (zg_log g)) ps (zg_tick g)).

  (* ------------------------------------------------------------------------------------------------------------- *)
  Lemma DB_acct : forall Xdrv kb c F d s mo RNG A k, DB Xdrv kb c F d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv kb c F d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_acct. exact HB. Qed.
  Lemma DB_weak : forall Xdrv kb c c' F d s mo RNG A k, c' <= c -> DB Xdrv kb c F d s mo RNG A k -> DB Xdrv kb c' F d s mo RNG A k.
  Proof. intros Xdrv kb c c' F d s mo RNG A k Hc HB. eapply D17b.ASU.MokA.MokPrimA.DB_weak; [exact Hc| exact HB]. Qed.
  Lemma capsp_vm : forall Xdrv P, D17b.ASU.MokA.MokPrimA.vstable (capsp Xdrv P).
  Proof. intros Xdrv P. eapply D17b.ASU.MokA.MokCapsKitA.flaws_vm; eassumption. Qed.
  Lemma CAPS_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (CAPS Xdrv).
  Proof. intros Xdrv. exact (capsp_vm Xdrv []). Qed.
  Lemma WD_vm : forall Xdrv w, D17b.ASU.MokA.MokPrimA.vstable (fun d => CAPS Xdrv d /\ WD w d).
  Proof.
    intros Xdrv w d d' [HC HW] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct w as [[[[slot hn] z] ds]|]; [| exact I]. destruct Hv as (_ & _ & _ & Hh & _). cbn in HW |- *. rewrite Hh. exact HW.
  Qed.
  Lemma IDF_vm : forall Xdrv a, D17b.ASU.MokA.MokPrimA.vstable (IDF Xdrv a).
  Proof.
    intros Xdrv [[ds|] zr] d d' HI Hv; cbn [IDF fst snd] in HI |- *.
    - destruct HI as (Hr & Ho & HC). split; [exact Hr| split; [exact Ho| exact (capsp_vm Xdrv _ _ _ HC Hv)]].
    - exact (CAPS_vm Xdrv _ _ HI Hv).
  Qed.

  (** return a value at a frame, weakening the budget *)
  Lemma dret {X} (a : X) Xdrv kb c c' F (Q : X -> DS -> D17b.ASU.MokA.MokLogicA.tassn) : c' <= c ->
    (forall d s mo RNG A k, DB Xdrv kb c' F d s mo RNG A k -> Q a d s mo RNG A k) -> dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) Q.
  Proof.
    intros Hc HQ. apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)| exact (HQ _ _ _ _ _ _ (DB_weak _ _ _ _ _ _ _ _ _ _ _ Hc HB))].
  Qed.

  (** dsl_hget: VM-private, and its record is its slot's, of the kind asked *)
  Lemma hget_T : forall kind Xdrv kb c F, D17b.ASU.MokA.MokPrimA.vstable F ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) Lz kind)
           (fun g d s mo RNG A k => DB Xdrv kb c F d s mo RNG A k /\
              match g with Some (slot, e) => nthN slot (d_h d) h_empty = e /\ h_kind e = kind | None => True end).
  Proof.
    intros kind Xdrv kb c F HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [exact (D17b.ASU.MokA.MokPrimA.VMP_choice NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ Xdrv kb c F HF)|].
    intros start. apply D17b.ASU.MokA.MokPrimA.dspecT_pure. intros d s mo RNG A k HB.
    split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|].
    destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d)) as [slot|] eqn:E; cbn [fst snd];
      (split; [exact HB|]); [split; [reflexivity| exact (hscan_kind _ _ _ _ _ _ _ E)]| exact I].
  Qed.

  Lemma kinc_stream : D17b.ASU.MokA.MokLogicA.kinc (Z.of_N (DSL_ARENA_HDR Lz + SIZEOF_z_stream)) = 0.
  Proof. vm_compute. reflexivity. Qed.

  (** THE LEMMA *)
  (** r1: the arm's start frame carries r6's headroom (deflateInit2's grants are fresh ticks below 2^32) *)
  #[local] Notation F0 Xdrv := (fun d => CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d).
  Lemma F0_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (F0 Xdrv).
  Proof. intros Xdrv. exact (D17b.ASU.MokA.MokPrimA.vstable_and _ _ (CAPS_vm Xdrv) D17b.ASU.MokA.MokPrimA.HR_vm). Qed.

  (** r3: the tick bound want_def hands on (arm 12's copy needs fresh ticks): the start's headroom less deflateInit2's
      five grants *)
  Definition TB (d : DS) : Prop := 0 <= d_alloc_n d <= 2 ^ 31 - 60.
  Lemma TB_vm : D17b.ASU.MokA.MokPrimA.vstable TB.
  Proof. intros d d' Ht (_ & _ & _ & _ & Hn & _). unfold TB in *. rewrite Hn. exact Ht. Qed.
  Lemma HR_TB : forall d, D17b.ASU.MokA.MokPrimA.HR d -> TB d.
  Proof. intros d [H0 H1]. unfold TB. lia. Qed.
  Lemma init2_tick : forall t sc cf lvl wb ml st a g,
    deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st (mkG t sc cf []) = Prog.MRet (a, g) ->
    exists k, zg_tick g = ZLiftFacts.ticks k t /\ (k <= 5)%nat.
  Proof.
    intros t sc cf lvl wb ml st a g E.
    destruct (ZLogDefInit.deflateInit2_run req_fa t sc cf (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st ZLogDefInit.req_fa_ok)
      as (r & g2 & E2 & _ & _ & CASES).
    pose proof (eq_trans (eq_sym E) E2) as Eq. injection Eq as Ea Eg. subst r g2.
    destruct CASES as [[_ LT]|(_ & _ & _ & _ & _ & _ & _ & _ & ->)].
    - destruct (ZLiftFacts.lt_tick _ _ _ LT) as (k & Hk & Hk5). exists k. split; [exact Hk| lia].
    - exists 5%nat. split; [reflexivity| lia].
  Qed.

  Theorem want_def_T : forall Xdrv kb c, 0 <= c ->
    dspecT (DB Xdrv kb (c + 5) (F0 Xdrv)) (want_def DMAL afreeD psa_so set_so_psa)
           (fun w => DB Xdrv kb (c + match w with Some _ => 1 | None => 0 end) (fun d => (CAPS Xdrv d /\ WD w d) /\ TB d)).
  Proof.
    intros Xdrv kb c Hc. unfold want_def.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (hget_T K_DEF Xdrv kb (c + 5) (F0 Xdrv) (F0_vm Xdrv))|].
    intros g. destruct g as [[slot e]|].
    { destruct (h_p e) as [o|] eqn:Ep; [destruct o as [bs|bs|z ds|z st]|];
        (apply D17b.ASU.MokA.MokLogicA.dspecT_ret; intros d s mo RNG A k (HB & Hs & Hk);
         split; [exact (DB_acct _ _ _ _ _ _ _ _ _ _ HB)|];
         destruct HB as (HD & (HC & Hr) & H1 & H2);
         split; [exact HD| split; [split; [split; [exact HC|]| exact (HR_TB _ Hr)]| split; lia]]);
        cbn [WD]; try exact I.
      rewrite Hs. destruct e as [ek ep en]. cbn in Ep, Hk |- *. subst. reflexivity. }
    (* a new stream: the arena push keeps the headroom (D17b.ASU.MokA.MokRunB.zalloc_G's second frame) *)
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb (c + 5) (F0 Xdrv)).
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [apply (D17b.ASU.MokA.MokRunB.zalloc_G NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK AMR SIZEOF_z_stream Xdrv kb
                  (c + 5) (CAPS Xdrv) D17b.ASU.MokA.MokPrimA.HR); [lia| exact (FLP Xdrv [] (Nat.le_0_l 10))| intros p d Hr; exact Hr]| |].
      - intros d s mo RNG A k ((HD & (HC & Hr) & H1 & H2) & _). rewrite kinc_stream, Z.add_0_r.
        split; [split; [exact HD| split; [exact HC| split; assumption]]| exact Hr].
      - intros a d s mo RNG A k ((HD & HC & H1 & H2) & Hr). split; [exact HD| split; [split; [exact HC| exact Hr]| split; assumption]]. }
    intros ok. destruct (negb ok).
    { apply (dret _ Xdrv kb (c + 5) (c + 0) (F0 Xdrv)); [lia|].
      intros d s mo RNG A k (HD & (HC & Hr) & H1 & H2).
      split; [exact HD| split; [split; [split; [exact HC| exact I]| exact (HR_TB _ Hr)]| split; lia]]. }
    do 5 (eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
          [exact (D17b.ASU.MokA.MokPrimA.VMP_choice NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ Xdrv kb (c + 5) _ (F0_vm Xdrv))| intros ?]).
    cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply D17b.ASU.MokA.MokPrimA.dspecT_pt. intros d0.
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [apply (ZLA _ req_fa G0 _ Xdrv kb c 5 d0 (CAPS Xdrv d0 /\ D17b.ASU.MokA.MokPrimA.HR d0)
                  (fun a => match fst a with Some _ => 1 | None => 0 end) (fun a d => IDF Xdrv a d /\ TB d) Hc)| |].
      - intros [HC HR0] ans gh E. destruct (INIT_DEF Xdrv d0 _ _ _ _ ans gh HC HR0 E) as [HL HF].
        destruct (init2_tick _ _ _ _ _ _ _ _ _ E) as (kt & Hkt & Hk5).
        assert (HT : forall ps, TB (D17b.ASU.MokA.MokPrimA.rplay d0 (rev (zg_log gh)) ps (zg_tick gh))).
        { intros ps. unfold TB, D17b.ASU.MokA.MokPrimA.rplay. cbn [d_alloc_n sd_alloc_n]. destruct HR0 as [H0 H1]. assert (H0' : 0 <= @d_alloc_n AsanCtrl.aptr zt zobj d0) by exact H0. assert (H1' : @d_alloc_n AsanCtrl.aptr zt zobj d0 + 64 < 2 ^ 31) by exact H1. clear H0 H1.
          change (2 ^ 31) with 2147483648 in *. rewrite Hkt, ZLiftFacts.ticks_eq; (try change (2 ^ 32) with 4294967296); lia. }
        split; [exact HL|]. rewrite D17b.ASU.MokA.MokPrimA.nlarge_rev.
        destruct ans as [[ds|] zr]; cbn [fst].
        + pose proof (D17b.ASU.MokA.MokDefLogA.deflateInit2_nlarge_ok _ _ _ _ _ _ _ _ _ _ _ E ltac:(cbn; discriminate)).
          split; [lia| split; [lia| intros ps Hlen; split; [exact (HF ps Hlen)| exact (HT ps)]]].
        + pose proof (D17b.ASU.MokA.MokDefLogA.deflateInit2_nlarge _ _ _ _ _ _ _ _ _ _ _ E).
          split; [lia| split; [lia| intros ps Hlen; split; [exact (HF ps Hlen)| exact (HT ps)]]].
      - intros d s mo RNG A k (-> & HD & HC & H1 & H2). split; [reflexivity|]. split; [exact HC|].
        split; [exact HD| split; lia].
      - intros ra d s mo RNG A k HB. exact HB. }
    intros [os zr]. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { exact (D17b.ASU.MokA.MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so Lz _ Xdrv kb
               (c + match os with Some _ => 1 | None => 0 end) _ (D17b.ASU.MokA.MokPrimA.vstable_and _ _ (IDF_vm Xdrv (os, zr)) TB_vm)). }
    intros u. destruct os as [ds|]; cbn [fst snd IDF].
    - lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b eqn:Erc end.
      + lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ ?n) _) _ => set (nn := n) end.
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun slot d s mo RNG A k =>
            DB Xdrv kb (c + 1) (fun d => (CAPS Xdrv d
                /\ nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds); h_n := nn |})
                /\ TB d) d s mo RNG A k).
        { apply D17b.ASU.MokA.MokPrimA.dspecT_pt. intros d0.
          eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := fun d s mo RNG A k =>
              (zr_rc zr = Z_OK /\ OIdef.OI_D (ZO_def (zr_strm zr) ds) /\ TB d0) /\
              (d = d0 /\ (DB Xdrv kb (c + 1) (capsp Xdrv (LibInvD.def_blks ds)) d s mo RNG A k /\ TB d)));
            [| intros d s mo RNG A k (-> & HD & ((Hr & Ho & HC) & Ht) & H1 & H2);
               split; [split; [exact Hr| split; [exact Ho| exact Ht]]| split; [reflexivity| split; [split; [exact HD| split; [exact HC| split; assumption]]| exact Ht]]]
             | intros ra d s mo RNG A k HB; exact HB].
          apply D17b.ASU.MokA.MokPrimA.dspecT_pure_pre. intros (_ & Ho & Ht0).
          eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
            [apply (D17b.ASU.MokA.MokTickA.dspecT_tall NMAX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput Lz KILLD K_DEF (Some (ZO_def (zr_strm zr) ds)) _)
                      (fun d s mo RNG A k => DB Xdrv kb (c + 1) (capsp Xdrv (LibInvD.def_blks ds)) d s mo RNG A k /\ TB d)
                      (fun slot => DB Xdrv kb (c + 1) (fun d => CAPS Xdrv d
                          /\ nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds); h_n := nn |}))
                      (fun d p => d_alloc_n d <= d_alloc_n (snd p) <= d_alloc_n d + 0))
            | intros d s mo RNG A k HP; exact HP |].
          - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
              [apply (HPL K_DEF (ZO_def (zr_strm zr) ds) _ Xdrv kb (c + 1) (LibInvD.def_blks ds)); [lia| discriminate| reflexivity| exact Ho|]
              | intros d s mo RNG A k [HB _]; exact HB | intros x d s mo RNG A k HB; exact HB].
            cbn [LibInvD.obj_blks]. apply Permutation_refl.
          - intros d s mo RNG A k (_ & Hd). unfold TB in Hd. apply (D17b.ASU.MokA.MokTickKitA.TK_hput RESV); lia.
          - intros x d s mo RNG A k ((HD & Hf & H1 & H2) & Hn). cbn [snd] in Hn.
            split; [exact HD| split; [split; [exact Hf| unfold TB in Ht0 |- *; lia]| split; assumption]]. }
        intros slot. eapply dret; [apply Z.le_refl|]. intros d s mo RNG A k (HD & ((HC & Hs) & Ht) & H1 & H2).
        split; [exact HD| split; [split; [split; [exact HC| exact Hs]| exact Ht]| split; assumption]].
      + apply D17b.ASU.MokA.MokPrimA.dspecT_false. intros d s mo RNG A k (_ & ((Hr & _) & _) & _). rewrite Hr in Erc. discriminate Erc.
    - apply (dret _ Xdrv kb (c + 0) (c + 0) (fun d => CAPS Xdrv d /\ TB d)); [lia|]. intros d s mo RNG A k (HD & (HC & Ht) & H1 & H2).
      split; [exact HD| split; [split; [split; [exact HC| exact I]| exact Ht]| split; assumption]].
  Qed.
End WantD2.
