(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 inflate_table(CODES) over the walk's
   relation. From the call site (ttr at tab_C, +0xb54: the three state stores next / lencode / lenbits and their shadow
   addresses' frame temporaries 8 / 344 / 336), the call through IbA_TabIa.itcall_ib, and the return (+0xbd4): built,
   on to CODELENS' loop head (clr at tab_L, +0xd64, have = 0 stored); not built, the msg, mode = BAD, the dispatch.
   zlib 1.4 (                       ): the call site is +0xae0, the return +0xb64, the loop head +0xd6c (reached
   through +0xd68, `mv s10,s6`); the call leaves s10 = in() and s4 = nlen's shadow address; put stays in frame 296. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_TabMa IbA_TabM2a IbA_TabM3a IbA_Tab10a IbA_Tab1a IbA_Tab2a IbA_Tab3a IbA_Tab4a IbA_Tab5a IbA_Tab6a IbA_Tab8a IbA_Tab9a IbA_Tab11a IbA_Tab12a IbA_TabFa IbA_TabIa IbA_FrSa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
(*           A08 speed (    (2)): clear every disjunction and <> fact of the context (a clear that fails is skipped) *)
Local Ltac clear_dn := repeat match goal with H : _ \/ _ |- _ => clear H | H : ~ _ |- _ => clear H end.
Local Strategy opaque [inflate_table].

(** a cell over memories that agree on its bytes *)
Lemma cell_eq_on : forall (M M' : word -> option byte) (a : Z) (k : nat) (x : Z),
  0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  (forall y : word, a <= bv_unsigned y < a + Z.of_nat k -> M' y = M y) ->
  cell s6a_segs M a k x -> cell s6a_segs M' a k x.
Proof.
  intros M M' a k x Ha Hak Heq Hc. unfold cell in *. destruct k as [|k']; [exact Hc|]. rewrite <- Hc.
  apply rdn_ext; rewrite u_zw_small by lia; [lia|]. intros y Hy. apply Heq. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.

Section Codes.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.
  Context {SCR : franges}.
  Hypothesis ITC : itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Abbreviation S := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v).

  (* a store into [S + 120, S + 168) (lencode .. distbits, the counters, next) while the mode is not LEN *)
  Lemma sf_wtab : forall (s : inflate_state) (M : word -> option byte) (a : Z) (bs : list byte),
    ib_sfields v s M -> is_mode s <> LEN -> S + 120 <= a -> a + Z.of_nat (length bs) <= S + 168 ->
    ib_sfields v s (wbytes M (zw a) bs).
  Proof.
    intros s M a bs SF Hm H1 H2.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_d_SW v C) as DSW.
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    unfold ib_sfields.
    split; [apply cell_write_other; [exact Smode | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Slast | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Sws | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Swh | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Swp | ..]; tb_zl|].
    split; [apply cells_write_other; [exact Swin | ..]; tb_zl|].
    split; [intros Hm'; contradiction|].
    apply (ibarrs_wbytes v); [lia | lia | lia | lia | lia | lia | exact Sarrs].
  Qed.

  (* the state block facts for a state that differs only in fields they do not read while the mode is not LEN *)
  Lemma sf_same_nolen : forall (s s' : inflate_state) (M : word -> option byte),
    ib_sfields v s M -> is_mode s' = is_mode s -> is_mode s <> LEN ->
    is_last s' = is_last s -> is_wsize s' = is_wsize s -> is_whave s' = is_whave s -> is_window s' = is_window s ->
    is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s -> is_wnext s' = is_wnext s ->
    is_sane s' = is_sane s -> ib_sfields v s' M.
  Proof.
    intros s s' M (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs) Em Hm El Ews Ewh Ewin Elen Ewk Ecd Ewn Esn.
    unfold ib_sfields. rewrite Em, El, Ews, Ewh, Ewin.
    split; [exact Smode|]. split; [exact Slast|]. split; [exact Sws|]. split; [exact Swh|]. split; [exact Swp|].
    split; [exact Swin|]. split; [intros Hm'; contradiction|].
    exact (ibarrs_same v s s' M Elen Ewk Ecd Ewn Esn Sarrs).
  Qed.

  Lemma ibmem_stab_a : forall (b : ibst) (I0 : Z) (M : word -> option byte) (a : Z) (bs : list byte),
    IBMEM v b I0 M -> is_mode (w_s (b_w b)) <> LEN -> S + 120 <= a -> a + Z.of_nat (length bs) <= S + 168 ->
    IBMEM v b I0 (wbytes M (zw a) bs).
  Proof.
    intros b I0 M a bs HM Hm H1 H2.
    pose proof (ibmem_sw1 v C b (b_w b) I0 M a bs HM ltac:(lia) ltac:(lia)
                  (sf_wtab _ _ a bs (ibmem_sf v b I0 M HM) Hm H1 H2) eq_refl eq_refl eq_refl eq_refl) as H.
    rewrite bset_w_self in H. exact H.
  Qed.

  (** the CODES call site's frame temporaries: the shadow addresses of next, lencode and lenbits *)
  Definition tfr2 (M : word -> option byte) : Prop :=
    cell s6a_segs M (FA + 0) 8 ((S + 160) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M (FA + 344) 8 ((S + 120) / 2 ^ 3 + 2147450880)
    /\ cell s6a_segs M (FA + 336) 8 ((S + 136) / 2 ^ 3 + 2147450880).

  Lemma tfr2_w : forall (M : word -> option byte) (a : Z) (bs : list byte),
    tfr2 M -> 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (a + Z.of_nat (length bs) <= FA + 0 \/ FA + 8 <= a) ->
    (a + Z.of_nat (length bs) <= FA + 336 \/ FA + 352 <= a) -> tfr2 (wbytes M (zw a) bs).
  Proof.
    intros M a bs (T8 & T344 & T336) H1 H2 H3 H4.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    split; [|split]; apply cell_write_other; first [eassumption | tb_zl].
  Qed.

  (** CODELENS' loop head (+0xd6c, zlib 1.4): the CODES table built, have = 0; s4 = nlen's shadow address, s10 = ZP
      (saved from s6; 1.3.1: s8 = &nlen, s10 = in()'s descriptor) *)
  Definition clr (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := w_s (b_w bx) in
    IBMEM v bx I0 M /\ HP M /\ IBFIX v R /\ IBVARS3 (b_w bx) R /\ tkeep v (b_w bx) R M /\ tfr2 M /\ tcells v s M
    /\ getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) /\ getr R 26 = zw ZP
    /\ cell s6a_segs M (S + 120) 8 (S + 1384) /\ is_lencode s = CDyn 0
    /\ cell s6a_segs M (S + 136) 4 (is_lenbits s) /\ cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * is_next s)
    /\ 1 <= is_lenbits s <= 15 /\ 2 <= is_next s <= it_room CODES /\ is_have s = 0 /\ is_mode s = TABLE
    /\ 257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30.

  Definition tab_okw (w : iw) : iw :=
    wset_s (tab_itw w (tab_itr w)) (iset_have (w_s (tab_itw w (tab_itr w))) 0).
  Definition tab_badw2 (w : iw) : iw :=
    wset_s (wset_c (tab_itw w (tab_itr w)) (icset_msg (w_c w) MSG_invalid_code_lengths_set))
           (iset_mode (w_s (tab_itw w (tab_itr w))) BAD).

  Lemma ret_tabT : ret_ok (zw tab_T).
  Proof. unfold tab_T, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.


  (** what the call site and the call leave at CODES' return (+0xbd4) *)
  Definition tcall_post (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                        (R2 : bvmap 5 word) (M2 : word -> option byte) : Prop :=
    let w := b_w bx in let r := tab_itr w in
    ib_mframeS v SCR M M2
    /\ getr R2 10 = zw (Callee6i.it_ret r)
    /\ (Callee6i.it_ret r = 0 \/ Callee6i.it_ret r = 1 \/ Callee6i.it_ret r = -1)
    /\ (forall q : reg, reg_in q it_clob_ib = false -> reg_in q [1; 10; 11; 12; 13; 14; 15; 20; 26]%bv = false ->
                        getr R2 q = getr R q)
    /\ getr R2 26 = zw AddrA.f_ib_in /\ getr R2 20 = zw ((S + 148) / 2 ^ 3 + 2147450880)
    /\ IBMEM v (bset_w bx (wset_s w (iset_work (iset_codes (w_s w) (Callee6i.it_tbl r)) (Callee6i.it_work r)))) I0 M2
    /\ HP M2
    /\ cell s6a_segs M2 (S + 160) 8 (S + 1384 + 4 * Callee6i.it_table r)
    /\ cell s6a_segs M2 (S + 136) 4 (Callee6i.it_bits r)
    /\ (Callee6i.it_ret r = 0 -> 1 <= Callee6i.it_bits r <= 15 /\ 0 + 2 <= Callee6i.it_table r <= 0 + it_room CODES)
    /\ cell s6a_segs M2 (S + 120) 8 (S + 1384) /\ tfr2 M2 /\ tfr v M2
    /\ cell s6a_segs M2 (FA + 392) 8 (ir_left (w_r w)) /\ cell s6a_segs M2 (FA + 296) 8 (bc_W v + ir_put (w_r w))
    /\ (forall a x, S + 144 <= a -> a + 4 <= S + 160 -> cell s6a_segs M a 4 x -> cell s6a_segs M2 a 4 x).

  (** the call site and the call *)
  Lemma tab_codes_call : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    ttr v bx I0 R M -> HP M -> is_mode (w_s (b_w bx)) = TABLE ->
    exists R2 M2, mstepsF s6a_segs RNG (mkst R (zw tab_C) M s6a_rom) (mkst R2 (zw tab_T) M2 s6a_rom)
      /\ tcall_post bx I0 R M R2 M2.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M (HM & HF & HV & HK & HT & H19h & HL7 & G24) HPM Hmode.
    pose proof HK as (K22 & KL & KT & Klf & KP & Kb & Kh & Kin).
    pose proof KT as (T32 & T88 & T240).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    set (w := b_w bx) in *.
    destruct (tab_call_codes RNG M R FA S (bc_sp v - FA) F9 G24 F24 ltac:(lia) Fa2 ltac:(lia) CS3 DS
                Am_S Am_F ltac:(lia) ZS ltac:(tb_fs) ltac:(tb_fs) ltac:(tb_fs) ltac:(tb_fs) T32 ltac:(tb_fs) ltac:(tb_fs)
                ltac:(intros y Hy; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros y Hy; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros y Hy; apply (bm_map_S _ _ _ _ HM); lia) FpF FpS FpSs)
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & R1_26 & R1_20 & FR1).
    assert (Hm' : is_mode (w_s w) <> LEN) by (rewrite Hmode; unfold TABLE, LEN; lia).
    pose proof (ibmem_ftmp v C bx I0 M 0 (Z_to_le_bytes 8 ((S + 160) / 2 ^ 3 + 2147450880)) HM ltac:(lia) ltac:(tb_len)
                  ltac:(left; tb_len) ltac:(tb_nfs)) as H1.
    pose proof (ibmem_stab_a bx I0 _ (S + 160) (Z_to_le_bytes 8 (S + 1384)) H1 Hm' ltac:(lia) ltac:(tb_len)) as H2.
    pose proof (ibmem_ftmp v C bx I0 _ 344 (Z_to_le_bytes 8 ((S + 120) / 2 ^ 3 + 2147450880)) H2 ltac:(lia)
                  ltac:(tb_len) ltac:(right; lia) ltac:(tb_nfs)) as H3.
    pose proof (ibmem_stab_a bx I0 _ (S + 120) (Z_to_le_bytes 8 (S + 1384)) H3 Hm' ltac:(lia) ltac:(tb_len)) as H4.
    pose proof (ibmem_ftmp v C bx I0 _ 336 (Z_to_le_bytes 8 ((S + 136) / 2 ^ 3 + 2147450880)) H4 ltac:(lia)
                  ltac:(tb_len) ltac:(right; lia) ltac:(tb_nfs)) as H5.
    pose proof (ibmem_stab_a bx I0 _ (S + 136) (Z_to_le_bytes 4 7) H5 Hm' ltac:(lia) ltac:(tb_len)) as HM1.
    set (M1 := wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 0))
                                                                (Z_to_le_bytes 8 ((S + 160) / 2 ^ 3 + 2147450880)))
                                                        (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384)))
                                                (zw (FA + 344)) (Z_to_le_bytes 8 ((S + 120) / 2 ^ 3 + 2147450880)))
                                        (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384)))
                                (zw (FA + 336)) (Z_to_le_bytes 8 ((S + 136) / 2 ^ 3 + 2147450880)))
                        (zw (S + 136)) (Z_to_le_bytes 4 7)) in *.
    assert (MF1 : ib_mframe v M M1) by (subst M1; tb_mfo 3; tb_mfo 0; tb_mfo 3; tb_mfo 0; tb_mfo 3; tb_mfw 0).
    assert (CK1 : forall a k x, (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                    (a + Z.of_nat k <= FA + 0 \/ FA + 8 <= a) -> (a + Z.of_nat k <= FA + 336 \/ FA + 352 <= a) ->
                    (a + Z.of_nat k <= S + 120 \/ S + 128 <= a) -> (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                    (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) ->
                    cell s6a_segs M a k x -> cell s6a_segs M1 a k x).
    { intros a k x Ha D1 D2 D3 D4 D5 Cx. subst M1.
      (*           A08 speed (    (2)): the side lias over this block's own disjunctions only (the others and the <>
         facts cleared); the original sentence after it *)
      first [ solve [ revert Ha D1 D2 D3 D4 D5; clear_dn; intros Ha D1 D2 D3 D4 D5;
                      repeat (apply cell_write_other; [| tb_len ..]); exact Cx ]
            | repeat (apply cell_write_other; [| tb_len ..]); exact Cx ]. }
    assert (TF2 : tfr2 M1).
    { subst M1. split; [|split]; repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia. }
    assert (C144 : cell s6a_segs M1 (S + 160) 8 (S + 1384 + 4 * 0)).
    { rewrite Z.mul_0_r, Z.add_0_r. subst M1. repeat (apply cell_write_other; [| tb_len ..]).
      apply cell_write_same; lia. }
    assert (C104 : cell s6a_segs M1 (S + 120) 8 (S + 1384)).
    { subst M1. repeat (apply cell_write_other; [| tb_len ..]). apply cell_write_same; lia. }
    assert (C120 : cell s6a_segs M1 (S + 136) 4 7) by (subst M1; apply cell_write_same; lia).
    pose proof (lens7_all (w_s w) H19h HL7) as L7.
    destruct (ITC bx I0 M1 R1 CODES 0 19 0 7 (S + 136) (zw tab_T) HM1 (HP_mf M M1 HPM MF1)
                ltac:(unfold IBFIX; rewrite !FR1 by reflexivity; exact HF) Hmode R1_10
                ltac:(rewrite R1_11; f_equal; lia) R1_12 R1_13 R1_14 R1_15 R1_1 ret_tabT ltac:(left; reflexivity)
                C144 C120 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros s0 Hs0; fold w; pose proof (L7 (0 + s0) ltac:(lia)); lia)
                ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s0 Hs0; fold w;
                      pose proof (L7 (0 + s0) ltac:(lia)); lia)
                ltac:(intros E; discriminate E) ltac:(lia) ltac:(lia) ltac:(cbn; lia))
      as (R2 & M2 & MS2 & R2_10 & Hrt & FR2 & HM2 & HP2 & C144' & C120' & Hok & MF2 & KP2).
    assert (CK2 : forall a k x, (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                    (a + Z.of_nat k <= S + 808 \/ S + 7176 <= a) -> (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) ->
                    (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                    cell s6a_segs M1 a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ha D1 D2 D3 Cx. apply (cell_eq_on M1 M2); [lia | lia | | exact Cx].
      intros y Hy.
      (*           A08 speed (    (2)): the side lias over this block's own disjunctions only (the others and the <>
         facts cleared); the original sentence after it *)
      first [ solve [ revert Ha D1 D2 D3; clear_dn; intros Ha D1 D2 D3; apply KP2; [lia | cbn [in_franges]; lia] ]
            | apply KP2; [lia | cbn [in_franges]; lia] ]. }
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    unfold tcall_post. cbv zeta.
    split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF1 MF2)|].
    split; [exact R2_10|]. split; [exact Hrt|].
    split; [intros q Q1 Q2; rewrite (FR2 q Q1); exact (FR1 q Q2)|].
    split; [rewrite FR2 by reflexivity; exact R1_26|].
    split; [rewrite FR2 by reflexivity; exact R1_20|].
    split; [exact HM2|]. split; [exact HP2|]. split; [exact C144'|]. split; [exact C120'|]. split; [exact Hok|].
    split; [apply CK2; [tb_zl .. | exact C104]|].
    split; [destruct TF2 as (U8 & U344 & U336); split; [|split]; apply CK2; try tb_zl; assumption|].
    split; [split; [|split]; apply CK2; try tb_zl; apply CK1; try tb_zl; assumption|].
    split; [apply CK2; [tb_zl .. | apply CK1; [tb_zl .. | exact KL]]|].
    split; [apply CK2; [tb_zl .. | apply CK1; [tb_zl .. | exact KP]]|].
    intros a x Ha1 Ha2 Cx. apply CK2; [tb_zl .. | apply CK1; [tb_zl .. | exact Cx]].
  Qed.

  (** built: have = 0 stored, on to CODELENS' loop head *)
  Lemma tab_codes_ok : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                              (R2 : bvmap 5 word) (M2 : word -> option byte),
    ttr v bx I0 R M -> HP M -> is_mode (w_s (b_w bx)) = TABLE ->
    257 <= is_nlen (w_s (b_w bx)) <= 286 -> 1 <= is_ndist (w_s (b_w bx)) <= 30 ->
    tcall_post bx I0 R M R2 M2 -> Callee6i.it_ret (tab_itr (b_w bx)) = 0 ->
    exists R1 M1, mstepsF s6a_segs RNG (mkst R2 (zw tab_T) M2 s6a_rom) (mkst R1 (zw tab_L) M1 s6a_rom)
      /\ ib_mframeS v SCR M M1 /\ clr (bset_w bx (tab_okw (b_w bx))) I0 R1 M1.
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M R2 M2 (HM & HF & HV & HK & HT & H19h & HL7 & G24) HPM Hmode Hnl Hnd TP Hrt0.
    unfold tcall_post in TP. cbv zeta in TP.
    destruct TP as (MF2 & R2_10 & Hrt & G2 & R2_26 & R2_20 & HM2 & HP2 & C144' & C120' & Hok & C104 & TF2 & TF & CL2
                    & CP2 & CT).
    pose proof HK as (K22 & KL & KT & Klf & KP & Kb & Kh & Kin).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof HT as (T128 & T132 & T136 & T140).
    pose proof (bm_fr _ _ _ _ HM2) as Hfr2.
    pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & _).
    assert (K9 : getr R2 9 = zw FA) by (rewrite G2 by reflexivity; exact F9).
    destruct TF as (T32 & T88 & T240).
    set (w := b_w bx) in *.
    unfold tab_okw.
    destruct (tab_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
    cbn [Callee6i.it_ret Callee6i.it_tbl Callee6i.it_table Callee6i.it_bits Callee6i.it_work fst snd] in *.
    subst rt. clear Hrt.
    destruct (Hok eq_refl) as (Hlb & Hnx).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    destruct (tab_t_ok RNG M2 R2 FA S (bc_sp v - FA) ZP (is_nlen (w_s w)) (is_ndist (w_s w)) K9 R2_10
                ltac:(rewrite G2 by reflexivity; exact K22) R2_20 ltac:(rewrite G2 by reflexivity; exact F20)
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) Hnl Hnd DS Am_S Am_F ltac:(lia) ZS2
                ltac:(tb_fs) T88 ltac:(tb_fs) ltac:(tb_fs) ltac:(apply CT; [lia | lia | exact T132])
                ltac:(apply CT; [lia | lia | exact T136])
                ltac:(intros y Hy; apply (bm_map_S _ _ _ _ HM2); lia) FpF FpS FpSs)
      as (R3 & MS3 & R3_26 & FR3).
    set (M3 := wbytes M2 (zw (S + 156)) (Z_to_le_bytes 4 0)).
    assert (C3 : forall a k x, (a + Z.of_nat k <= S + 156 \/ S + 160 <= a) -> 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
                   cell s6a_segs M2 a k x -> cell s6a_segs M3 a k x)
      by (intros a k x D Ha1 Ha2 Cx; subst M3; apply cell_write_other; [exact Cx | ..]; tb_len).
    assert (G3 : forall q : reg, reg_in q it_clob_ib = false -> reg_in q [1; 10; 11; 12; 13; 14; 15; 20; 26]%bv = false ->
                 getr R3 q = getr R q).
    { intros q Q1 Q2. rewrite (FR3 q); [exact (G2 q Q1 Q2)|]. eapply reg_in_sub; [| exact Q2]; reflexivity. }
    exists R3, M3. split; [exact MS3|].
    assert (MF23 : ib_mframe v M2 M3) by (subst M3; tb_mfw 3).
    assert (MF3 : ib_mframeS v SCR M M3) by exact (ib_mframeS_trans_r v SCR _ _ _ MF2 MF23).
    split; [exact MF3|].
    unfold clr. rewrite b_w_bset.
    pose proof (ibmem_sfree_a v C _ I0 M2 (S + 156) (Z_to_le_bytes 4 0) HM2 ltac:(lia) ltac:(tb_len)) as HM3.
    fold M3 in HM3.
    split.
    { pose proof (ibmem_ws v C _ (wset_s (tab_itw w (0, tbl, nx, lb, wk)) (iset_have (w_s (tab_itw w (0, tbl, nx, lb, wk))) 0))
                    I0 M3 HM3) as HM4.
      rewrite bset_w_twice in HM4. apply HM4; try reflexivity.
      apply (sf_same_nolen _ _ _ (ibmem_sf v _ _ _ HM3)); try reflexivity.
      rewrite b_w_bset. cbn [w_s wset_s is_mode iset_work iset_codes]. rewrite Hmode. unfold TABLE, LEN. lia. }
    split; [exact (HP_mf M2 M3 HP2 MF23)|].
    split; [unfold IBFIX; rewrite !G3 by reflexivity; exact HF|].
    split; [unfold IBVARS3 in *; rewrite !G3 by reflexivity; exact HV|].
    split.
    { unfold tkeep. cbv zeta. rewrite !G3 by reflexivity.
      split; [exact K22|]. split; [apply C3; [tb_zl | tb_zl | tb_zl | exact CL2]|].
      split; [split; [|split]; apply C3; try tb_zl; assumption|].
      split; [exact Klf|]. split; [apply C3; [tb_zl | tb_zl | tb_zl | exact CP2]|].
      split; [exact Kb|]. split; [exact Kh | exact Kin]. }
    split.
    { destruct TF2 as (U8 & U344 & U336). split; [|split]; apply C3; try tb_zl; assumption. }
    split.
    { unfold tcells. cbn [tab_itw w_s wset_s wset_r iset_have iset_work iset_lenbits iset_next iset_lencode iset_codes
                          is_ncode is_nlen is_ndist is_have].
      split; [apply C3; [tb_zl | tb_zl | tb_zl | apply CT; [lia | lia | exact T128]]|].
      split; [apply C3; [tb_zl | tb_zl | tb_zl | apply CT; [lia | lia | exact T132]]|].
      split; [apply C3; [tb_zl | tb_zl | tb_zl | apply CT; [lia | lia | exact T136]]|].
      subst M3. apply cell_write_same; lia. }
    split; [rewrite FR3 by reflexivity; exact R2_20|].
    split; [exact R3_26|].
    split; [apply C3; [tb_zl | tb_zl | tb_zl | exact C104]|].
    cbn [tab_itw w_s wset_s wset_r iset_have iset_work iset_lenbits iset_next iset_lencode iset_codes
         is_lencode is_lenbits is_next is_have is_mode is_nlen is_ndist].
    split; [reflexivity|].
    split; [apply C3; [tb_zl | tb_zl | tb_zl | exact C120']|].
    split; [apply C3; [tb_zl | tb_zl | tb_zl | exact C144']|].
    split; [exact Hlb|]. split; [lia|]. split; [reflexivity|]. split; [exact Hmode|].
    split; [exact Hnl | exact Hnd].
  Qed.

  (** not built: the msg, mode = BAD, the dispatch *)
  Lemma tab_codes_bad : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                               (R2 : bvmap 5 word) (M2 : word -> option byte),
    ttr v bx I0 R M -> HP M -> tcall_post bx I0 R M R2 M2 -> Callee6i.it_ret (tab_itr (b_w bx)) <> 0 ->
    exists R1 M1, mstepsF s6a_segs RNG (mkst R2 (zw tab_T) M2 s6a_rom) (mkst R1 (zw pcb_disp) M1 s6a_rom)
      /\ ib_mframeS v SCR M M1 /\ IBMEM v (bset_w bx (tab_badw2 (b_w bx))) I0 M1 /\ HP M1
      /\ IBHEAD v (tab_badw2 (b_w bx)) R1 /\ IBVARS v (tab_badw2 (b_w bx)) R1
      /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r (tab_badw2 (b_w bx)))).
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M R2 M2 (HM & HF & HV & HK & HT & H19h & HL7 & G24) HPM TP Hrt0.
    unfold tcall_post in TP. cbv zeta in TP.
    destruct TP as (MF2 & R2_10 & Hrt & G2 & R2_26 & R2_20 & HM2 & HP2 & C144' & C120' & Hok & C104 & TF2 & TF & CL2
                    & CP2 & CT).
    pose proof HK as (K22 & KL & KT & Klf & KP & Kb & Kh & Kin).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    pose proof (bx_d_ZS v C) as DZS.
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZW v C) as DZW.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (DS : S + 7176 <= FA \/ FA + 472 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : ZP + 112 <= FA \/ FA + (bc_sp v - FA) <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      exact (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). }
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F20).
    pose proof (bm_fr _ _ _ _ HM2) as Hfr2.
    pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & ZZ2 & _).
    assert (K9 : getr R2 9 = zw FA) by (rewrite G2 by reflexivity; exact F9).
    set (w := b_w bx) in *.
    unfold tab_badw2.
    destruct (tab_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
    cbn [Callee6i.it_ret Callee6i.it_tbl Callee6i.it_table Callee6i.it_bits Callee6i.it_work fst snd] in *.
    assert (Hrt1 : rt = 1 \/ rt = -1) by lia. clear Hrt Hrt0 Hok.
    assert (E10 : getr R2 10 = zw (rt mod 2 ^ 64))
      by (rewrite R2_10; destruct Hrt1 as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
    assert (Rr : rt mod 2 ^ 64 <> 0 /\ 0 <= rt mod 2 ^ 64 < 2 ^ 64)
      by (split; [|split]; destruct Hrt1 as [-> | ->]; vm_compute; first [reflexivity | intros Hq; discriminate Hq]).
    assert (ShZ : cell s6a_segs M2 (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M2 ZP 112); [lia | lia | lia | exact ZZ2 | lia]).
    assert (Sh8 : cell s6a_segs M2 (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M2 S 7176); [lia | lia | lia | exact ZS2 | lia]).
    destruct (tab_t_bad RNG M2 R2 FA S ZP (bc_sp v - FA) (ir_left (w_r w)) (bc_W v + ir_put (w_r w)) (rt mod 2 ^ 64)
                K9 E10 (proj1 Rr) (proj2 Rr)
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) CZ3 Klf DS DZS DZF Am_S Am_Z Am_F ltac:(lia)
                ltac:(tb_fs) ShZ ltac:(tb_fs) ltac:(tb_fs) Sh8 CL2 CP2 ltac:(tb_fs) ltac:(tb_fs)
                ltac:(intros y Hy; apply (bm_map_Z _ _ _ _ HM2); lia)
                ltac:(intros y Hy; apply (bm_map_S _ _ _ _ HM2); lia)
                ltac:(intros y Hy; apply (bm_map_f _ _ _ _ HM2); lia) FpF FpS FpSs FpZ FpZs)
      as (R3 & MS3 & R3_19 & R3_12 & FR3).
    set (M3 := wbytes (wbytes M2 (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_codes)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)).
    (* zlib 1.4: the dispatch head writes left back to frame 392 *)
    set (M4 := wbytes M3 (zw (FA + 392)) (Z_to_le_bytes 8 (ir_left (w_r w)))).
    assert (G3 : forall q : reg, reg_in q it_clob_ib = false ->
                 reg_in q [1; 10; 11; 12; 13; 14; 15; 19; 20; 26]%bv = false -> getr R3 q = getr R q).
    { intros q Q1 Q2. rewrite (FR3 q); [| eapply reg_in_sub; [| exact Q2]; reflexivity].
      apply G2; [exact Q1 | eapply reg_in_sub; [| exact Q2]; reflexivity]. }
    exists R3, M4. split; [exact MS3|].
    assert (MF23 : ib_mframe v M2 M4) by (subst M4 M3; tb_mfo 0; tb_mfo 3; tb_mfw 4).
    assert (MF3 : ib_mframeS v SCR M M4) by exact (ib_mframeS_trans_r v SCR _ _ _ MF2 MF23).
    split; [exact MF3|].
    split.
    { subst M4. apply (ibmem_f400 v _ _ _ _ C).
      pose proof (ibmem_sf v _ _ _ HM2) as SF2. rewrite b_w_bset in SF2.
      destruct SF2 as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
      apply (ibmem_sstore v _ _ I0 M2 M3 C HM2); [intros x Hx; subst M3; apply wbytes_grows, wbytes_grows, Hx
                                                 | | | | reflexivity | reflexivity | reflexivity | reflexivity].
      - intros x X1 X2. subst M3. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
      - unfold ib_sfields. cbn [tab_itw w_s wset_s wset_c wset_r is_mode is_last is_wsize is_whave is_window
                                is_lencode is_distcode is_lenbits is_distbits is_codes iset_mode iset_work iset_lenbits
                                iset_next iset_lencode iset_codes] in *.
        subst M3.
        split; [apply cell_write_same; lia|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Slast | ..] | ..]; tb_len|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Sws | ..] | ..]; tb_len|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Swh | ..] | ..]; tb_len|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Swp | ..] | ..]; tb_len|].
        split; [apply cells_write_other; [apply cells_write_other; [exact Swin | ..] | ..]; tb_len|].
        split; [intros Hm; exfalso; vm_compute in Hm; discriminate Hm|].
        apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len |].
        apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len | exact Sarrs].
      - exists tab_msg_codes. subst M3. apply cell_write_other; [apply cell_write_same; lia | ..]; tb_len. }
    split; [exact (HP_mf M2 M4 HP2 MF23)|].
    split.
    { unfold IBHEAD, IBFIX. rewrite !G3 by reflexivity.
      split; [exact HF|]. split; [rewrite FR3 by reflexivity; exact R2_26 | exact R3_19]. }
    split.
    { unfold IBVARS3 in HV. unfold IBVARS. cbv zeta. rewrite !G3 by reflexivity.
      destruct HV as (V27 & V18 & V21). split; [exact V27|]. split; [exact V18|]. split; [exact V21 | exact R3_12]. }
    (* zlib 1.4: the dispatch head's store of left to frame 392 is the last *)
    match goal with |- cell _ _ _ _ ?x => replace x with (ir_left (w_r w)) by reflexivity end.
    subst M4. apply cell_write_same; lia.
  Qed.

  Lemma tab_codes : forall (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    ttr v bx I0 R M -> HP M -> is_mode (w_s (b_w bx)) = TABLE ->
    257 <= is_nlen (w_s (b_w bx)) <= 286 -> 1 <= is_ndist (w_s (b_w bx)) <= 30 ->
    (Callee6i.it_ret (tab_itr (b_w bx)) = 0 ->
       exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_C) M s6a_rom) (mkst R1 (zw tab_L) M1 s6a_rom)
         /\ ib_mframeS v SCR M M1 /\ clr (bset_w bx (tab_okw (b_w bx))) I0 R1 M1)
    /\ (Callee6i.it_ret (tab_itr (b_w bx)) <> 0 ->
       exists R1 M1, mstepsF s6a_segs RNG (mkst R (zw tab_C) M s6a_rom) (mkst R1 (zw pcb_disp) M1 s6a_rom)
         /\ ib_mframeS v SCR M M1 /\ IBMEM v (bset_w bx (tab_badw2 (b_w bx))) I0 M1 /\ HP M1
         /\ IBHEAD v (tab_badw2 (b_w bx)) R1 /\ IBVARS v (tab_badw2 (b_w bx)) R1
         /\ cell s6a_segs M1 (FA + 392) 8 (ir_left (w_r (tab_badw2 (b_w bx))))).
  Proof.
    fp_ctx v C RNG FP.
    intros bx I0 R M HT HPM Hmode Hnl Hnd.
    destruct (tab_codes_call bx I0 R M HT HPM Hmode) as (R2 & M2 & MS2 & TP).
    split.
    - intros Hok. destruct (tab_codes_ok bx I0 R M R2 M2 HT HPM Hmode Hnl Hnd TP Hok) as (R1 & M1 & MS & MF & CL).
      exists R1, M1. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS)|]. split; [exact MF | exact CL].
    - intros Hbad. destruct (tab_codes_bad bx I0 R M R2 M2 HT HPM TP Hbad) as (R1 & M1 & MS & P).
      exists R1, M1. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS) | exact P].
  Qed.
End Codes.
End FXG.
