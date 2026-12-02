(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_G4La.v (md5                                 ): LN. paths to the top level, AddrA values by name; no input pad: my four HNE-2 A7 footprint lemmas (ia_fpI4, ia_fpIs4, ia_fpIsh4, ia_in4) keep their names but are restated for the driver's unpadded input [I0, I0 + NI), guard 0 < NI (edition 2) *)
(* ASan inflate() G4 relational library (       ,           ). The arms of G4 keep next in registers: TABLE's NEEDBITS
   loop and CODELENS (s5 / a1 / a3 / s11) leave frame 496 at the arm entry's next until a store (LENLENS's loop entry,
   CODELENS's loop end, the BAD exits). LMEMAn is InflCtx6a r5's LMEMAN (LMEMA with frame 496 holding some next,
   the leave posts' memory), with its lifts of
   J6A/InflMemS6a's kit, the footprint facts the walks take (named as the walks name them) and the layout facts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflMemS6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* membership in ia_fslots / ia_objs by walking the list *)
Ltac ia_inl := cbn [In]; repeat (first [left; reflexivity | right]).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Lib.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** LMEMA with frame 496 holding some next (InflCtx6a r5's LMEMAN), and frame 504 the dispatch's (S + 92) >> 3: the
      arms G4's arms end in (LEN_ from CODELENS, CODELENS from LENLENS) take it at their entry, and no G4 loop writes
      it *)
  Definition LMEMAn (w : iw) (M : word -> option byte) : Prop :=
    LMEMAN v w M /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).

  Lemma lmemAn_N : forall w M, LMEMAn w M -> LMEMAN v w M.
  Proof. intros w M H. exact (proj1 H). Qed.
  Lemma lmemAn_504 : forall w M, LMEMAn w M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Proof. intros w M H. exact (proj2 H). Qed.

  Lemma lmemAn_of : forall w M, LMEMA v w M -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) -> LMEMAn w M.
  Proof. intros w M H C5. split; [| exact C5]. exists (ir_next (w_r w)). destruct w as [s c r]. destruct r. exact H. Qed.

  (* the memory facts of LMEMAn other than next's slot, as an LMEMA for some walk state with the same s / c *)
  Lemma lmemAn_open : forall w M, LMEMAn w M ->
    exists r0, LMEMA v (wset_r w r0) M /\ ir_put r0 = ir_put (w_r w) /\ ir_out r0 = ir_out (w_r w)
               /\ ir_ret r0 = ir_ret (w_r w).
  Proof.
    intros w M ((n & H) & _). exists (irset_next (w_r w) n). split; [exact H|].
    destruct w as [s c r]. destruct r. cbn. repeat split.
  Qed.

  (** next written to frame 496: LMEMA *)
  Lemma lmemAn_next : forall w M, ictxA v -> LMEMAn w M -> 0 <= ir_put (w_r w) <= NO ->
    LMEMA v w (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (I0 + ir_next (w_r w)))).
  Proof.
    intros w M C ((n & HM) & _) Hp.
    pose proof (lmemA_next v (wset_r w (irset_next (w_r w) n)) (w_r w) M C HM eq_refl eq_refl eq_refl Hp) as H.
    destruct w as [s c r]. destruct r. exact H.
  Qed.

  (** new C locals (any next; put / out / ret kept), memory unchanged *)
  Lemma lmemAn_rset : forall w r' M, LMEMAn w M -> ir_put r' = ir_put (w_r w) -> ir_out r' = ir_out (w_r w) ->
    ir_ret r' = ir_ret (w_r w) -> LMEMAn (wset_r w r') M.
  Proof.
    intros w r' M ((n & HM) & C5) Ep Eo Er. split; [exists n | exact C5].
    apply (lmemA_rset v (wset_r w (irset_next (w_r w) n)) (irset_next r' n) M HM);
      destruct w as [s c r]; destruct r; destruct r'; cbn in *; congruence.
  Qed.

  (* a store into the state block misses frame 504 *)
  Lemma c504_S : forall M a bs, ictxA v -> cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3) -> S <= a ->
    a + Z.of_nat (length bs) <= S + 7176 -> cell s6a_segs (wbytes M (zw a) bs) (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Proof.
    intros M a bs C C5 H1 H2.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (DSF : S + 7176 <= FA \/ FA + (sp - FA) <= S).
    { apply (ptw_iv S 7176 FA (sp - FA)); [lia | lia |].
      intros x Hx Hc. apply (proj1 (proj2 (ia_d_sS v C x Hx))). lia. }
    apply cell_write_other; [exact C5 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia | lia |].
    cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  Qed.

  (** one store into the state block *)
  Lemma lmemAn_sw : forall (w : iw) (s' : inflate_state) (M : word -> option byte) (a : Z) (bs : list byte),
    ictxA v -> LMEMAn w M -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    isl_scalars s6a_segs IA_LENFIX IA_DISTFIX (wbytes M (zw a) bs) S (ISP ZP WB) (iset_head s' (ca_hd v)) ->
    cells s6a_segs (wbytes M (zw a) bs) (S + 168) 2 2 320 (arr_get (is_lens s')) ->
    cells s6a_segs (wbytes M (zw a) bs) (S + 808) 2 2 288 (arr_get (is_work s')) ->
    cells s6a_segs (wbytes M (zw a) bs) (S + 1384) 4 4 1444 (arr_get (is_codes s')) ->
    (WN <> 0 -> is_window s' = is_window (w_s w)) -> 0 <= ir_put (w_r w) <= NO ->
    LMEMAn (wset_s w s') (wbytes M (zw a) bs).
  Proof.
    intros w s' M a bs C ((n & HM) & C5) H1 H2 Csc Cl Cw Ct Hwin Hput. split; [exists n | exact (c504_S M a bs C C5 H1 H2)].
    exact (lmemA_sw v (wset_r w (irset_next (w_r w) n)) s' M a bs C HM H1 H2 Csc Cl Cw Ct Hwin Hput).
  Qed.

  (** one store into a scalar field *)
  Lemma lmemAn_sfield : forall (w : iw) (s' : inflate_state) (M : word -> option byte) (o : Z) (bs : list byte),
    ictxA v -> LMEMAn w M ->
    (0 <= o /\ o + Z.of_nat (length bs) <= 168 \/ 7160 <= o /\ o + Z.of_nat (length bs) <= 7176) ->
    isl_scalars s6a_segs IA_LENFIX IA_DISTFIX (wbytes M (zw (S + o)) bs) S (ISP ZP WB) (iset_head s' (ca_hd v)) ->
    is_lens s' = is_lens (w_s w) -> is_work s' = is_work (w_s w) -> is_codes s' = is_codes (w_s w) ->
    is_window s' = is_window (w_s w) -> 0 <= ir_put (w_r w) <= NO ->
    LMEMAn (wset_s w s') (wbytes M (zw (S + o)) bs).
  Proof.
    intros w s' M o bs C ((n & HM) & C5) Ho Csc El Ew Ec Ewin Hput.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    split; [exists n | apply (c504_S M (S + o) bs C C5); lia].
    exact (lmemA_sfield v (wset_r w (irset_next (w_r w) n)) s' M o bs C HM Ho Csc El Ew Ec Ewin Hput).
  Qed.

  (** a change that misses every range LMEMA reads and frame 504 *)
  Lemma lmemAn_agree : forall (w : iw) (M M' : word -> option byte) (F : franges),
    ictxA v -> LMEMAn w M -> agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M' ->
    (forall a n, ia_rd v a n -> disj_franges F a n) -> disj_franges F (FA + 488) (Z.of_nat 8) ->
    StackA.stk_shz0 s6a_segs M' CSP IA_CSTK -> 0 <= ir_put (w_r w) <= NO -> LMEMAn w M'.
  Proof.
    intros w M M' F C ((n & HM) & C5) HA HG Hinv DJ DJ5 Hstk Hput.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    split; [exists n | apply (cell_agree_out s6a_segs F M M' _ _ _ HA DJ5); [lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C5]].
    exact (lmemA_agree v (wset_r w (irset_next (w_r w) n)) M M' F C HM HA HG Hinv DJ Hstk Hput).
  Qed.

  (** a frame CONST slot *)
  Lemma ia_fs : forall w M o c, LMEMA v w M -> In (o, c) (ia_fslots v) -> cell s6a_segs M (FA + o) 8 c.
  Proof. intros w M o c HM Hin. exact (proj2 (la_fr _ _ _ HM) o c Hin). Qed.

  Section Fp.
    Variable RNG : footprint.
    Hypothesis FP : IAFP v RNG.
    Hypothesis C : ictxA v.

    Lemma ia_fpF : rng RNG FA 640.
    Proof using FP C.
      pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
      apply (rng_sub RNG FA (sp - FA)); [apply (fa_obj _ _ FP); unfold ia_objs; ia_inl | lia | lia].
    Qed.

    Lemma ia_fpS : rng RNG S 7176.
    Proof using FP. apply (fa_obj _ _ FP). unfold ia_objs. ia_inl. Qed.

    Lemma ia_fpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
    Proof using FP C.
      pose proof (ia_S v C) as (CS1 & CS2 & CS3).
      pose proof (sh_rng_div RNG S 7176 (fa_sh _ _ FP S 7176 ltac:(left; unfold ia_objs; ia_inl))) as H.
      unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
    Qed.

    Lemma ia_fpZ : rng RNG ZP 112.
    Proof using FP. apply (fa_obj _ _ FP). unfold ia_objs. ia_inl. Qed.

    Lemma ia_fpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
    Proof using FP C.
      pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
      pose proof (sh_rng_div RNG ZP 112 (fa_sh _ _ FP ZP 112 ltac:(left; unfold ia_objs; ia_inl))) as H.
      unfold shlo, shln in H.
      replace ((ZP + 112 - 1) / 2 ^ 3 - ZP / 2 ^ 3 + 1) with 14 in H; [exact H|].
      change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
    Qed.

    Lemma ia_fpI : rng RNG I0 NI.
    Proof using FP C. pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). exact (fa_in _ _ FP ltac:(lia)). Qed.

    Lemma ia_fpIs : rng RNG (I0 / 2 ^ 3 + 2147450880) ((I0 + NI - 1) / 2 ^ 3 - I0 / 2 ^ 3 + 1).
    Proof using FP C.
      pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). assert (HNI : 0 < NI) by lia.
      exact (sh_rng_div RNG I0 NI (fa_sh _ _ FP I0 NI (or_intror (or_introl (conj eq_refl HNI))))).
    Qed.

    (**                  , the driver's input: the four lemmas my 1.4 walks cite under these names, restated for the
        driver's UNPADDED input [I0, I0 + NI) (in my minigzip world they were about the padded [I0 + 4, I0 + NI));
        the guard is 0 < NI *)
    Lemma ia_fpI4 : 0 < NI -> rng RNG I0 NI.
    Proof using FP C. intros _. exact ia_fpI. Qed.

    Lemma ia_fpIs4 : 0 < NI -> rng RNG (I0 / 2 ^ 3 + 2147450880) ((I0 + NI - 1) / 2 ^ 3 - I0 / 2 ^ 3 + 1).
    Proof using FP C. intros _. exact ia_fpIs. Qed.

    Lemma ia_fpIsh4 : 0 < NI -> rng RNG (shadow_of I0) (Z.of_nat (nshz I0 NI)).
    Proof using FP C.
      intros HNI. exact (fa_sh _ _ FP I0 NI (or_intror (or_introl (conj eq_refl HNI)))).
    Qed.

    Lemma ia_in4 : forall w M, LMEMA v w M -> 0 < NI ->
      shz s6a_segs M I0 NI /\ LayoutA.amem_rng I0 NI /\ rng RNG I0 NI
      /\ rng RNG (I0 / 2 ^ 3 + 2147450880) ((I0 + NI - 1) / 2 ^ 3 - I0 / 2 ^ 3 + 1).
    Proof using FP C.
      intros w M HM H0. pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
      split; [exact (proj1 (proj2 (proj2 (la_sh _ _ _ HM))) H0)|].
      split; [first [exact Am_I | unfold LayoutA.amem_rng in *; lia]|].
      split; [exact ia_fpI | exact ia_fpIs].
    Qed.
  End Fp.

  (** the layout facts the walks take *)
  Lemma ia_lay : ictxA v ->
    0 < FA < 2 ^ 59 /\ FA mod 32 = 0 /\ FA + 640 <= sp /\ 0 < S < 2 ^ 47 /\ S mod 16 = 0 /\ S + 7176 <= 2 ^ 47
    /\ (S + 7176 <= FA \/ FA + 640 <= S) /\ LayoutA.amem_rng FA 640 /\ LayoutA.amem_rng S 7176
    /\ 0 < ZP < 2 ^ 47 /\ ZP mod 8 = 0 /\ ZP + 112 <= 2 ^ 47 /\ (ZP + 112 <= S \/ S + 7176 <= ZP)
    /\ (ZP + 112 <= FA \/ FA + 640 <= ZP) /\ LayoutA.amem_rng ZP 112
    /\ 0 < I0 /\ I0 + NI <= 2 ^ 47 /\ 4 <= NI < 2 ^ 31 /\ LayoutA.amem_rng I0 NI.
  Proof.
    intros C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (I47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    assert (DSF : S + 7176 <= FA \/ FA + (sp - FA) <= S).
    { apply (ptw_iv S 7176 FA (sp - FA)); [lia | lia |].
      intros x Hx Hc. apply (proj1 (proj2 (ia_d_sS v C x Hx))). lia. }
    assert (DZF : ZP + 112 <= FA \/ FA + (sp - FA) <= ZP).
    { apply (ptw_iv ZP 112 FA (sp - FA)); [lia | lia |].
      intros x Hx Hc. apply (proj1 (proj2 (ia_d_sZ v C x Hx))). lia. }
    pose proof (ia_d_ZS v C) as DZS. unfold sep in DZS.
    assert (AmF : LayoutA.amem_rng FA 640) by (unfold amem_rng in *; lia).
    repeat split; try lia; assumption.
  Qed.
End Lib.
End FXG.
