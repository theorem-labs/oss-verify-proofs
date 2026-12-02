(* reloc14 b6a1f7b2ad5a41e2501477171fd5ce4d *)
(*            (ZIB_A, the entry, part 2 composed,           ): IbEntA2's three walks and IbEntA2b's four in a row,
   from __asan_stack_malloc_0's return (+0x80) to the dispatch head (+0x37c), for the call's constants v (ibctx, IBFP,
   the callees' sp = FA): the registers the head asks (IBFIX, IBHEAD, IBVARS), every constant frame slot, put, and
   the state / z_stream / `next` cells the entry writes. Each walk's cells are carried through the later walks by
   their exact write lists (agree_out); the shadow facts the later walks read are carried the same way.
   zlib 1.4 (unit-d           ): IbEntA1's registers at + 0x80 (s2 = out, s4 = out_desc, s6 = strm, s10 = in(),
   s9 = SHB; in_desc in frame 432); the head pcb_disp = + 0x378 after `sd s3,392(s1)`. The post is IBHEAD's and
   IBVARS's registers at 1.4 (x22 = strm, x26 = in(), x19 = left = wsize, x27 = hold = 0, x18 = bits = 0, x21 = have,
   x12 = W + put = window), the 49 slots of ib_fslots, left in frame 392, and the client cells the entry writes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require Import IbEntA1 IbEntA2 IbEntA2b.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** disj_franges one range at a time *)
Lemma disj_cons : forall a n F b m, disj_franges [(a, n)] b m -> disj_franges F b m -> disj_franges ((a, n) :: F) b m.
Proof.
  intros a n F b m D1 D2 x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|Hin].
  - apply (D1 x Hx). cbn [in_franges]. left. exact Hin.
  - exact (D2 x Hx Hin).
Qed.
Lemma disj_nil : forall b m, disj_franges [] b m.
Proof. intros b m x _ Hin. exact Hin. Qed.
(*           (    , the Qed): a write and a cell at constant offsets from ONE base, checked by computation (one boolean
   reflexivity in the proof term in place of a lia certificate per pair) *)
Lemma disj_off : forall B o1 m o2 n, (o1 + m <=? o2) || (o2 + n <=? o1) = true ->
  disj_franges [(B + o2, n)] (B + o1) m.
Proof.
  intros B o1 m o2 n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  apply Bool.orb_true_iff in H. destruct H as [H|H]; apply Z.leb_le in H; lia.
Qed.
(*            a write and a cell at constant offsets inside two blocks [X, X + LX) and [Y, Y + LY) that one separation
   keeps apart; the four offset bounds checked by computation *)
Lemma disj_sep : forall X LX Y LY o1 m o2 n, (X + LX <= Y \/ Y + LY <= X) ->
  (0 <=? o1) && (o1 + m <=? LX) && (0 <=? o2) && (o2 + n <=? LY) = true ->
  disj_franges [(Y + o2, n)] (X + o1) m.
Proof.
  intros X LX Y LY o1 m o2 n D H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  repeat rewrite Bool.andb_true_iff in H. destruct H as (((H1 & H2) & H3) & H4).
  apply Z.leb_le in H1, H2, H3, H4. lia.
Qed.
Lemma or_swap : forall A B : Prop, A \/ B -> B \/ A.
Proof. intros A B [H|H]; [right|left]; exact H. Qed.

(** the shadow of an aligned range [P, P + len) apart from a 64-byte 32-aligned frame N misses N's 8 shadow bytes *)
Lemma sh_sh_apart : forall N P len, N mod 32 = 0 -> P mod 8 = 0 -> 0 <= P -> 0 < len -> 0 <= N ->
  (P + len <= N \/ N + 64 <= P) ->
  disj_franges [(N / 2 ^ 3 + 2147450880, 8)] (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros N P len HN HP HP0 Hl HN0 D y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in Hy by lia.
  rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

(* a separation fact kept out of lia's sight (lia splits every disjunction in its context); disj1 names one at a
   time *)
Definition hid (P : Prop) : Prop := P.
Ltac hide_disj := repeat match goal with H : ?A \/ ?B |- _ => change (hid (A \/ B)) in H end.
(*           (helper under             ,     ): keep only the Z-arithmetic facts, LINEARLY (each Prop fact reverted or
   cleared once, then intros), so lia does not specialize every carried cell / frame clause (            c8/c9 profile:
   LiaTuning zify_spec_premise over ~115k-370k premise tries per tr_cells call). The original lia stays the fallback. *)
Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Ltac keep_ar :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then revert H else clear H
         end;
  intros.
Ltac lia_ka := first [ solve [ keep_ar; lia ] | lia ].
(* one range of a write list against [b, b + m) *)
Ltac disj1_lia :=
  let y := fresh "y" in let Hy := fresh "Hy" in let Hin := fresh "Hin" in
  intros y Hy Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[]];
  (*           (pz3 Ltac profile: one carry = 13 disj1 calls, 223 keep_ar, 132 whole-context lias): a write and a cell in
     ONE block are apart by their constant offsets alone, and in two blocks by the ONE separation that names both bases, so
     try lia over just those facts first; the earlier closers stay the fallback *)
  first [ solve [ clear - Hy Hin; lia ]
        | match goal with D : hid _ |- _ => unfold hid in D; solve [ clear - Hy Hin D; lia ] end
        | lia_ka
        | match goal with D : hid _ |- _ => unfold hid in D; revert D; keep_ar; lia end
        | lia | match goal with D : hid _ |- _ => unfold hid in D; lia end ].
(*            a two-block pair by its one separation and computed bounds (disj_sep), either orientation *)
Ltac disj1_sep :=
  match goal with
  | D : hid (?X + ?LX <= ?Y \/ ?Y + ?LY <= ?X) |- disj_franges [(?Y + ?o2, ?n)] (?X + ?o1) ?m =>
      apply (disj_sep X LX Y LY o1 m o2 n); [exact D | reflexivity]
  | D : hid (?Y + ?LY <= ?X \/ ?X + ?LX <= ?Y) |- disj_franges [(?Y + ?o2, ?n)] (?X + ?o1) ?m =>
      apply (disj_sep X LX Y LY o1 m o2 n); [exact (or_swap _ _ D) | reflexivity]
  end.
(*            the same-base pair by computation first (disj_off), then the two-block pair (disj_sep), else the lia closers *)
Ltac disj1 := first [ solve [ apply disj_off; reflexivity ] | solve [ disj1_sep ] | disj1_lia ].
Ltac disjL := repeat first [ apply disj_nil | (apply disj_cons; [disj1 |]) ].
(* a cell of the old memory, carried to the new one past a write list (the cell misses every write) *)
Ltac tr_cells Mo Mn AG :=
  repeat match goal with
  | H : cell s6a_segs Mo ?a ?w ?v |- _ =>
      let H' := fresh "T" in
      assert (H' : cell s6a_segs Mn a w v)
        by (eapply cell_agree_out; [exact AG | disjL | lia_ka | lia_ka | exact H]);
      clear H
  end.
(* one cell per call (         ): the same carry as tr_cells, for one cell, so a walk step carries one cell per sentence *)
Ltac tr_cell1 Mo Mn AG :=
  match goal with
  | H : cell s6a_segs Mo ?a ?w ?v |- _ =>
      let H' := fresh "T" in
      assert (H' : cell s6a_segs Mn a w v)
        by (eapply cell_agree_out; [exact AG | disjL | lia_ka | lia_ka | exact H]);
      clear H
  end.
(* a writable range of the current memory, from one of the carried facts *)
Ltac wr := intros ?x ?Hx;
  match goal with H : forall y : word, _ -> ?Mk y <> None |- ?Mk _ <> None => apply H; lia end.
(* a shadow fact past a write list of client ranges, NF's 8 shadow bytes, from the per-range lemmas *)
Ltac sh_tr AG H DX AmX :=
  eapply shz0_agree; [exact AG | | exact H];
  repeat first [ apply disj_nil
               | (apply disj_cons; [first [ apply DX; apply AmX; lia
                                          | apply sh_sh_apart; [lia | lia | lia | lia | lia | assumption] ] |]) ].
(* the writable bytes grow *)
Ltac tr_mapped Mo Mn G :=
  repeat match goal with
  | H : forall x : word, ?lo <= bv_unsigned x < ?hi -> Mo x <> None |- _ =>
      let H' := fresh "W" in
      assert (H' : forall x : word, lo <= bv_unsigned x < hi -> Mn x <> None) by (intros x Hx; apply G, H, Hx);
      clear H
  end.
(* a register through the walks' frame clauses (each `forall q, reg_in q L = false -> ..`) *)
Ltac keepr :=
  repeat match goal with
  | H : forall q, @?P q -> getr ?R' q = getr ?R q |- context [getr ?R' ?r] => rewrite (H r) by reflexivity
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Ent.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis CSPe : bc_CSP v = fa_of (bc_sp v).
  Local Abbreviation sp := (bc_sp v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation S := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v). Local Abbreviation CP := (bc_CP v). Local Abbreviation NF := (bc_NF v).

  Lemma ib_entry_b : forall (M : word -> option byte) (R : bvmap 5 word) (NIN NN W ws : Z),
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 10 = zw NF ->
    getr R 18 = zw AddrA.f_ib_out -> getr R 20 = zw CP -> getr R 22 = zw ZP -> getr R 25 = zw SHB ->
    getr R 26 = zw AddrA.f_ib_in ->
    0 <= NIN < 2 ^ 63 -> 0 <= NN < 2 ^ 31 -> 0 < ws < 2 ^ 31 -> 0 <= W < 2 ^ 63 ->
    shz0 s6a_segs M ZP 112 -> shz0 s6a_segs M S 7176 ->
    cell s6a_segs M (ZP + 56) 8 S -> cell s6a_segs M ZP 8 NIN -> (NIN <> 0 -> cell s6a_segs M (ZP + 8) 4 NN) ->
    cell s6a_segs M (S + 88) 8 W -> cell s6a_segs M (S + 72) 4 ws ->
    cell s6a_segs M (FA + 432) 8 CP ->
    mapped M FA (sp - FA) -> mapped M NF IB_NFR -> mapped M (shadow_of NF) 8 -> mapped M ZP 112 -> mapped M S 7176 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_ret0) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ getr R' 2 = zw FA /\ getr R' 8 = zw sp /\ getr R' 9 = zw FA /\ getr R' 23 = zw (NF + 32)
      /\ getr R' 25 = zw SHB /\ getr R' 22 = zw ZP /\ getr R' 26 = zw AddrA.f_ib_in /\ getr R' 19 = zw ws
      /\ getr R' 27 = zw 0 /\ getr R' 18 = zw 0 /\ getr R' 21 = zw (if NIN =? 0 then 0 else NN)
      /\ getr R' 12 = zw W
      /\ getr R' 1 = getr R 1 /\ getr R' 3 = getr R 3 /\ getr R' 4 = getr R 4
      /\ (forall o c, In (o, c) (ib_fslots v) -> cell s6a_segs M' (FA + o) 8 c)
      /\ cell s6a_segs M' (FA + 392) 8 ws /\ cell s6a_segs M' (shadow_of (NF + 32)) 1 0
      /\ cell s6a_segs M' (NF + 32) 8 NIN
      /\ cell s6a_segs M' (S + 8) 4 TYPE /\ cell s6a_segs M' (S + 12) 4 0 /\ cell s6a_segs M' (S + 76) 4 0
      /\ cell s6a_segs M' (ZP + 48) 8 0
      /\ agree_out [(FA, 472); (NF, 40); (shadow_of NF, 8); (ZP + 48, 8); (S + 8, 8); (S + 76, 4)] M M'
      /\ (forall x : word, M x <> None -> M' x <> None).
  Proof using fx v C RNG FP.
  (*      (           ): the 11-15 ib_entry_b does not use CSPe (its importers apply it without that argument); the
     faster carries' lias would pick the equation up, so it is cleared here to keep the old arity *)
  clear CSPe.
    intros M R NIN NN W ws H2 H8 H9 H10 H18 H20 H22 H25 H26 Hnin Hnn Hws HW Z0 S0 CS CN CNN CW Cws C432
      MF MN MSN MZ MS.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_d_fN v C) as DfN0. pose proof (bx_d_ZS v C) as DZS.
    pose proof (bx_am v C) as (Am_C & Am_F0 & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
    assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
    unfold IB_SAVE, IB_NFR in *.
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (F47 : sp <= 2 ^ 47) by lia.
    assert (Am_F : amem_rng FA 472) by (clear - Am_F0 Fa1; unfold amem_rng in *; lia).
    assert (DfZ : ZP + 112 <= FA \/ FA + 472 <= ZP).
    { pose proof (iv_apart ZP 112 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))); lia))). lia. }
    assert (DfS : S + 7176 <= FA \/ FA + 472 <= S).
    { pose proof (iv_apart S 7176 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sS v C x Hx))); lia))). lia. }
    assert (DNZ : ZP + 112 <= NF \/ NF + 64 <= ZP).
    { pose proof (iv_apart ZP 112 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNS : S + 7176 <= NF \/ NF + 64 <= S).
    { pose proof (iv_apart S 7176 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sS v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DfN : NF + 64 <= FA \/ FA + 472 <= NF) by lia.
    (* the footprint *)
    pose proof (fp_frame472 v RNG FP C) as Rf.
    (*           (    ): (NF, IB_NFR) is ib_objs' second element; `cbn; tauto` over the whole context took 4.4 s u *)
    pose proof (fp_obj _ _ FP NF IB_NFR ltac:(first [ unfold ib_objs; cbn [In]; right; left; reflexivity | cbn; tauto ])) as Rn.
    unfold IB_NFR in Rn.
    pose proof (fp_ZP v RNG FP) as Rz. pose proof (fp_S v RNG FP) as Rs.
    pose proof (fp_shZP v RNG FP C) as Rzs. pose proof (fp_shS v RNG FP C) as Rss.
    pose proof (sh_rng_div RNG NF IB_NFR
                  (fp_sh _ _ FP NF IB_NFR ltac:(first [ left; unfold ib_objs; cbn [In]; right; left; reflexivity
                                                      | left; cbn; tauto ]))) as Rns.
    unfold shlo, shln, IB_NFR in Rns.
    replace ((NF + 64 - 1) / 2 ^ 3 - NF / 2 ^ 3 + 1) with 8 in Rns by (clear - CNF3; Z.div_mod_to_equations; lia).
    (* NF's 8 shadow bytes apart from the frame, the z_stream, the state and NF *)
    pose proof (sh8_apart NF FA 472 FA (FA + 472) Am_N Am_F ltac:(lia) ltac:(lia) ltac:(lia)) as DFsh.
    pose proof (sh8_apart NF NF 64 NF (NF + 64) Am_N Am_N ltac:(lia) ltac:(lia) ltac:(lia)) as DNsh.
    pose proof (sh8_apart NF ZP 112 ZP (ZP + 112) Am_N Am_Z ltac:(lia) ltac:(lia) ltac:(lia)) as DZsh.
    pose proof (sh8_apart NF S 7176 S (S + 7176) Am_N Am_S ltac:(lia) ltac:(lia) ltac:(lia)) as DSsh.
    assert (ShN : shadow_of NF = nfsh NF) by (unfold nfsh; rewrite ShadowSym.shadow_of_div; reflexivity).
    rewrite ShN in MSN |- *. unfold mapped in *.
    (* the shadow facts the walks read, apart from every write list (client ranges and NF's shadow) *)
    assert (DZ : forall a n, amem_rng a n -> disj_franges [(a, n)] (shadow_of ZP) (Z.of_nat (nshz ZP 112)))
      by (intros a n Ha; exact (shadow_rng_apart a n ZP 112 Ha Am_Z ltac:(lia))).
    assert (DS : forall a n, amem_rng a n -> disj_franges [(a, n)] (shadow_of S) (Z.of_nat (nshz S 7176)))
      by (intros a n Ha; exact (shadow_rng_apart a n S 7176 Ha Am_S ltac:(lia))).
    assert (AmAny : forall a n, (FA <= a /\ a + n <= FA + 472) \/ (ZP <= a /\ a + n <= ZP + 112)
                                \/ (S <= a /\ a + n <= S + 7176) \/ (NF <= a /\ a + n <= NF + 64) -> amem_rng a n).
    { intros a n Ha. unfold amem_rng in *.
      destruct Ha as [Ha|[Ha|[Ha|Ha]]]; [destruct Am_F as [A|A] | destruct Am_Z as [A|A] | destruct Am_S as [A|A]
                                         | destruct Am_N as [A|A]]; lia. }
    clear Am_C Am_F0.
    assert (S8 : S mod 8 = 0) by (clear - CS3; Z.div_mod_to_equations; lia).
    assert (NS : 0 <= NF / 2 ^ 3 < 2 ^ 44) by (clear - CNF1 CNF2 Ei; Z.div_mod_to_equations; lia).
    hide_disj.
    (* ---- A1 ---- *)
    destruct (ib_ea1 RNG M R FA NF H9 H10 H25 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) CNF3 DfN
                ltac:(unfold nfsh; unfold hid in DFsh; lia) ltac:(unfold nfsh; unfold hid in DNsh; lia)
                ltac:(intros x Hx; apply MF; lia) ltac:(intros x Hx; apply MN; lia) MSN Rf Rn Rns)
      as (R1 & M1 & MS1 & R1_15 & R1_14 & R1_13 & R1_19 & FR1 & C464 & CSH4 & AG1 & G1).
    unfold nfsh in *.
    assert (Z1 : shz0 s6a_segs M1 ZP 112) by sh_tr AG1 Z0 DZ AmAny.
    assert (S1 : shz0 s6a_segs M1 S 7176) by sh_tr AG1 S0 DS AmAny.
    clear Z0 S0.
    assert (CNN1 : NIN <> 0 -> cell s6a_segs M1 (ZP + 8) 4 NN)
      by (intros N1; eapply cell_agree_out; [exact AG1 | disjL | lia | lia | exact (CNN N1)]).
    clear CNN.
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    do 2 (try tr_cell1 M M1 AG1).
    tr_cells M M1 AG1. tr_mapped M M1 G1.
    (* ---- A2 ---- *)
    destruct (ib_ea2 RNG M1 R1 FA ZP S ltac:(keepr; exact H9) ltac:(keepr; exact H22) ltac:(keepr; exact H25)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DfZ DfS DZS Am_F Am_Z Am_S Z1 S1
                ltac:(assumption) ltac:(wr) ltac:(wr) ltac:(wr) Rf Rz Rs Rzs Rss)
      as (R2 & M2 & MS2 & R2_17 & R2_16 & FR2 & C192 & C368 & C360 & C216 & C272 & C64 & C208 & CZ48 & CS8 & AG2 & G2).
    assert (Z2 : shz0 s6a_segs M2 ZP 112) by sh_tr AG2 Z1 DZ AmAny.
    assert (S2 : shz0 s6a_segs M2 S 7176) by sh_tr AG2 S1 DS AmAny.
    clear Z1 S1.
    assert (CNN2 : NIN <> 0 -> cell s6a_segs M2 (ZP + 8) 4 NN)
      by (intros N1; eapply cell_agree_out; [exact AG2 | disjL | lia | lia | exact (CNN1 N1)]).
    clear CNN1.
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    do 2 (try tr_cell1 M1 M2 AG2).
    tr_cells M1 M2 AG2. tr_mapped M1 M2 G2.
    (* ---- A3 ---- *)
    destruct (ib_ea3 RNG M2 R2 FA ZP S NF NIN ltac:(keepr; exact H9) R2_17 ltac:(keepr; exact H22)
                ltac:(keepr; exact H25) ltac:(keepr; exact R1_14) ltac:(keepr; exact R1_15) ltac:(keepr; exact R1_13)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hnin
                DfZ DfS DZS DfN DNZ DNS Am_F Am_Z Am_S Z2 S2 ltac:(assumption) ltac:(wr) ltac:(wr) ltac:(wr) ltac:(wr)
                Rf Rz Rs Rn Rzs Rss)
      as (R3 & M3 & MS3 & R3_5 & R3_11 & R3_23 & R3_10 & FR3 & CS12 & C280 & CS76 & C248 & CN32 & C112 & C104 & C96
          & AG3 & G3).
    assert (Z3 : shz0 s6a_segs M3 ZP 112) by sh_tr AG3 Z2 DZ AmAny.
    assert (S3 : shz0 s6a_segs M3 S 7176) by sh_tr AG3 S2 DS AmAny.
    clear Z2 S2.
    assert (CNN3 : NIN <> 0 -> cell s6a_segs M3 (ZP + 8) 4 NN)
      by (intros N1; eapply cell_agree_out; [exact AG3 | disjL | lia | lia | exact (CNN2 N1)]).
    clear CNN2.
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    do 2 (try tr_cell1 M2 M3 AG3).
    tr_cells M2 M3 AG3. tr_mapped M2 M3 G3.
    (* ---- B0 ---- *)
    destruct (ib_eb0 RNG M3 R3 FA ZP S NIN NN ltac:(keepr; exact H9) R3_10 R3_11 ltac:(keepr; exact R2_17)
                ltac:(keepr; exact H25) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hnin Hnn
                DfS DfZ Am_F Am_Z Am_S Z3 S3 CNN3 ltac:(wr) Rf Rz Rzs Rs Rss)
      as (R4 & M4 & MS4 & R4_21 & R4_12 & FR4 & C304 & AG4 & G4).
    assert (S4 : shz0 s6a_segs M4 S 7176) by sh_tr AG4 S3 DS AmAny.
    clear Z3 S3 CNN3.
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    do 2 (try tr_cell1 M3 M4 AG4).
    tr_cells M3 M4 AG4. tr_mapped M3 M4 G4.
    (* ---- B1 ---- *)
    destruct (ib_eb1 RNG M4 R4 FA ZP S CP AddrA.f_ib_out W ws ltac:(keepr; exact H9) ltac:(keepr; exact R2_17)
                ltac:(keepr; exact H25) ltac:(keepr; exact R3_5) ltac:(keepr; exact R2_16) ltac:(keepr; exact R3_10)
                R4_12 ltac:(keepr; exact H20) ltac:(keepr; exact H18)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(vm_compute; split; congruence) HW Hws DfS Am_F Am_S S4
                ltac:(assumption) ltac:(assumption) ltac:(wr) Rf Rs Rss)
      as (R5 & M5 & MS5 & R5_27 & R5_18 & R5_19 & R5_12 & R5_24 & FR5 & C288 & C200 & C312 & C256 & C176 & C184 & C328
          & C320 & C232 & C224 & C376 & C384 & C440 & AG5 & G5).
    assert (S5 : shz0 s6a_segs M5 S 7176) by sh_tr AG5 S4 DS AmAny.
    clear S4.
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    do 2 (try tr_cell1 M4 M5 AG5).
    tr_cells M4 M5 AG5. tr_mapped M4 M5 G5.
    (* ---- B2 ---- *)
    destruct (ib_eb2 RNG M5 R5 FA ZP S ltac:(keepr; exact H9) ltac:(keepr; exact R2_17) ltac:(keepr; exact H22)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(wr) Rf)
      as (R6 & M6 & MS6 & FR6 & C128 & C424 & C408 & C56 & C8 & C168 & C120 & C416 & C40 & C48 & C152 & C72 & C144
          & C16 & C160 & AG6 & G6).
    assert (S6 : shz0 s6a_segs M6 S 7176) by sh_tr AG6 S5 DS AmAny.
    clear S5.
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    do 2 (try tr_cell1 M5 M6 AG6).
    tr_cells M5 M6 AG6. tr_mapped M5 M6 G6.
    (* ---- B3 ---- *)
    destruct (ib_eb3 RNG M6 R6 FA ZP S ws ltac:(keepr; exact H9) ltac:(keepr; exact H26) ltac:(keepr; exact H22)
                ltac:(keepr; exact R5_24) ltac:(keepr; exact R5_19)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hws DfS Am_F Am_S
                ltac:(assumption) S6 ltac:(wr) Rf Rss)
      as (R7 & M7 & MS7 & FR7 & C352 & C136 & C24 & C400 & C264 & C80 & C392 & AG7 & G7).
    clear S6.
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    do 2 (try tr_cell1 M6 M7 AG7).
    tr_cells M6 M7 AG7.
    exists R7, M7.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2
                     (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                     (mstepsF_trans s6a_segs RNG _ _ _ MS5 (mstepsF_trans s6a_segs RNG _ _ _ MS6 MS7))))))|].
    (* the registers: each through the walks that keep it *)
    split; [keepr; exact H2|]. split; [keepr; exact H8|]. split; [keepr; exact H9|].
    split; [keepr; exact R3_23|]. split; [keepr; exact H25|]. split; [keepr; exact H22|].
    split; [keepr; exact H26|]. split; [keepr; exact R5_19|]. split; [keepr; exact R5_27|].
    split; [keepr; exact R5_18|]. split; [keepr; exact R4_21|]. split; [keepr; exact R5_12|].
    split; [keepr; reflexivity|]. split; [keepr; reflexivity|]. split; [keepr; reflexivity|].
    (* the cells *)
    split.
    { intros o c Hin. unfold ib_fslots in Hin. cbn [In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-;
                                         first [assumption | match goal with |- ?G => idtac "SLOT-E3" G end; fail]|]).
      contradiction. }
    split; [assumption|].
    split; [replace (shadow_of (NF + 32)) with (NF / 2 ^ 3 + 2147450880 + 4)
              by (rewrite ShadowSym.shadow_of_div; clear - CNF3; Z.div_mod_to_equations; lia); assumption|].
    do 5 (split; [assumption|]).
    split.
    { intros x Hx. cbn [in_franges] in Hx.
      rewrite (AG7 x ltac:(cbn [in_franges]; lia)), (AG6 x ltac:(cbn [in_franges]; lia)),
        (AG5 x ltac:(cbn [in_franges]; lia)), (AG4 x ltac:(cbn [in_franges]; lia)), (AG3 x ltac:(cbn [in_franges]; lia)),
        (AG2 x ltac:(cbn [in_franges]; lia)), (AG1 x ltac:(cbn [in_franges]; lia)).
      reflexivity. }
    intros x Hx. apply G7, G6, G5, G4, G3, G2, G1, Hx.
  Qed.
End Ent.
End FXG.
