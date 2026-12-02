(*      SPEED EDITION (           ,           , proof only, statements SAME): IbEntA3's disj1_lia with a targeted second stage (the one hidden separation naming both bases), this text only (#[local]), one carry per sentence; zify flag line #[local] (           ) *)
(* reloc14 18e95b611096c8a38f1995cf64cc3239 *)
(*            (ZIB_A, E3 part c,           ): from __asan_stack_malloc_0's return (+0x80) to the dispatch head (+0x37c)
   with the loop's invariant at the start state, the ASan twin of                          The call's memory at the
   return [ib_callmemA] lists what the walk and IBMEM read (P's ib_callmem, plus the save area, frame 432, the shadow
   facts, the runtime cells, mem_inv and the asan windows); IbEntA3.ib_entry_b's six write ranges miss every one of
   them, so IBMEM holds at the head for InfBackStart.ib_start. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv InfBackMu InfBackX InfBackStart.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require Import IbEntA1 IbEntA2 IbEntA3.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the shadow of [P, P + len) misses the 8 shadow bytes of a 32-aligned 64-byte frame N it is apart from *)
Lemma sh_nf_apart : forall N P len, N mod 32 = 0 -> 0 <= P -> 0 < len -> 0 <= N -> (P + len <= N \/ N + 64 <= P) ->
  disj_franges [(shadow_of N, 8)] (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros N P len HN HP0 Hl HN0 D y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
  unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Lemma amem_sub : forall a n b k, amem_rng a n -> a <= b -> b + k <= a + n -> 0 <= k -> amem_rng b k.
Proof. intros a n b k H H1 H2 H3. unfold amem_rng in *. lia. Qed.

(** zlib 1.4 (unit-d           ): IBMEM's bm_put asks SOME cell at FA + 296, a slot the 1.4 entry does not write:
    eight mapped bytes hold a cell (the little-endian decode is the encode's inverse on a list of its own length) *)
Lemma bytes_le_nonneg : forall bs : list byte, 0 <= bytes_le_to_Z bs.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z]; [lia|].
  apply Z.lor_nonneg. split; [exact (proj1 (bv_unsigned_in_range _ b)) | apply Z.shiftl_nonneg; exact IH].
Qed.

Lemma le_bytes_of_bytes : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range _ b) as Hb. change (bv_modulus 8) with (2 ^ 8) in Hb.
  pose proof (bytes_le_nonneg bs) as Hr.
  assert (Hhi : forall i, 8 <= i -> Z.testbit (bv_unsigned b) i = false).
  { intros i Hi. rewrite <- (Z.mod_small (bv_unsigned b) (2 ^ 8)) by lia. apply Z.mod_pow2_bits_high. lia. }
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8).
    apply Z.bits_inj'. intros i Hi.
    destruct (Z.ltb_spec i 8) as [L|L].
    + rewrite Z.mod_pow2_bits_low by lia. rewrite Z.lor_spec, Z.shiftl_spec_low by lia. apply orb_false_r.
    + rewrite Z.mod_pow2_bits_high by lia. symmetry. apply Hhi. exact L.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8) with (bytes_le_to_Z bs); [exact IH|].
    apply Z.bits_inj'. intros i Hi.
    rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec by lia.
    rewrite Hhi by lia. replace (i + 8 - 8) with i by lia. reflexivity.
Qed.

Lemma cell_of_mapped8 : forall (M : word -> option byte) a, 0 <= a -> a + 8 <= 2 ^ 64 ->
  (forall x : word, a <= bv_unsigned x < a + 8 -> M x <> None) -> exists v, cell s6a_segs M a 8 v.
Proof.
  intros M a Ha Ha8 HM.
  assert (E : forall k, (k < 8)%nat -> exists b, M (zw (a + Z.of_nat k)) = Some b).
  { intros k Hk. destruct (M (zw (a + Z.of_nat k))) as [b|] eqn:Eb; [exists b; reflexivity|].
    exfalso. apply (HM (zw (a + Z.of_nat k))); [| exact Eb].
    change (zw (a + Z.of_nat k)) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa (a + Z.of_nat k)).
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa_unsigned by lia. lia. }
  destruct (E 0%nat ltac:(lia)) as (b0 & E0). destruct (E 1%nat ltac:(lia)) as (b1 & E1).
  destruct (E 2%nat ltac:(lia)) as (b2 & E2). destruct (E 3%nat ltac:(lia)) as (b3 & E3).
  destruct (E 4%nat ltac:(lia)) as (b4 & E4). destruct (E 5%nat ltac:(lia)) as (b5 & E5).
  destruct (E 6%nat ltac:(lia)) as (b6 & E6). destruct (E 7%nat ltac:(lia)) as (b7 & E7).
  assert (BA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at s6a_segs M a [b0; b1; b2; b3; b4; b5; b6; b7]).
  { split; [lia|]. split; [cbn [length]; lia|].
    intros i Hi. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mrd.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa with zw.
    cbn [length] in Hi.
    do 8 (destruct i as [|i]; [first [ rewrite E0 | rewrite E1 | rewrite E2 | rewrite E3 | rewrite E4 | rewrite E5
                                     | rewrite E6 | rewrite E7 ]; reflexivity|]).
    lia. }
  exists (bytes_le_to_Z [b0; b1; b2; b3; b4; b5; b6; b7]). unfold cell.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_rdn s6a_segs M a _ 0 8 BA ltac:(cbn; lia)) as RD.
  replace (a + Z.of_nat 0) with a in RD by lia.
  (* Lib.Mem reads through Lib.PropExec's rdn, MemRel's cell through PropExec's: the same fixpoint *)
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.rdn with OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.rdn in RD.
  change (zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.wa a). rewrite RD.
  f_equal. exact (eq_sym (le_bytes_of_bytes [b0; b1; b2; b3; b4; b5; b6; b7])).
Qed.

(* a client cell (cells) of the old memory, carried past a write list *)
Ltac ctr AG X := eapply cell_agree_out; [exact AG | disjL | lia | lia | exact X].
Ltac cstr AG X := eapply cells_agree_out; [exact AG | disjL | lia | lia | lia | exact X].
(*      SPEED EDITION (           , proof only; this text only, #[local]): IbEntA3's disj1_lia with one more stage
   second: the hidden separation that names BOTH the cell's base and the write's base, unfolded, with the arithmetic
   facts (keep_ar). IbEntA3's stages follow unchanged. (c26 Ltac profile of the carries: 98% of their time was the stage
   that tries every hidden separation with keep_ar + lia.) *)
Local Ltac base_of e := lazymatch e with ?x + _ => base_of x | ?x - _ => base_of x | _ => e end.
#[local] Ltac disj1_lia ::=
  let y := fresh "y" in let Hy := fresh "Hy" in let Hin := fresh "Hin" in
  intros y Hy Hin; cbn [in_franges] in Hin; destruct Hin as [Hin|[]];
  first [ solve [ clear - Hy Hin; lia ]
        | lazymatch type of Hy with
          | ?a <= _ < _ =>
              lazymatch type of Hin with
              | ?b <= _ < _ =>
                  let ba := base_of a in
                  let bb := base_of b in
                  match goal with
                  | D : hid ?P |- _ =>
                      lazymatch P with
                      | context [ba] =>
                          lazymatch P with
                          | context [bb] => unfold hid in D; solve [ revert D; keep_ar; lia ]
                          end
                      end
                  end
              end
          end
        | match goal with D : hid _ |- _ => unfold hid in D; solve [ clear - Hy Hin D; lia ] end
        | lia_ka
        | match goal with D : hid _ |- _ => unfold hid in D; revert D; keep_ar; lia end
        | lia | match goal with D : hid _ |- _ => unfold hid in D; lia end ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section EntA.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Hypothesis CSPe : bc_CSP v = fa_of (bc_sp v).
  Local Abbreviation sp := (bc_sp v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation S := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v). Local Abbreviation CP := (bc_CP v). Local Abbreviation NF := (bc_NF v).
  Local Abbreviation W := (bc_W v). Local Abbreviation WN := (bc_WN v). Local Abbreviation R0 := (bc_R0 v).
  Local Abbreviation NIN := (bc_NIN v). Local Abbreviation NN := (bc_NN v). Local Abbreviation INP := (bc_INP v).
  Local Abbreviation INN := (bc_INN v). Local Abbreviation CSP := (bc_CSP v).

  (** the call's memory at __asan_stack_malloc_0's return *)
  Definition ib_callmemA (M : word -> option byte) (ist : inflate_state) (win : arr) (bytes : list Z)
             (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst) : Prop :=
    roda_clear M
    /\ cell s6a_segs M (ZP + 56) 8 S /\ cell s6a_segs M ZP 8 NIN /\ (NIN <> 0 -> cell s6a_segs M (ZP + 8) 4 NN)
    /\ cell s6a_segs M (S + 72) 4 (is_wsize ist) /\ cell s6a_segs M (S + 88) 8 W
    /\ cell s6a_segs M (S + 80) 4 (is_wnext ist) /\ cell s6a_segs M (S + 7160) 4 (is_sane ist)
    /\ cells s6a_segs M (S + 168) 2 2 320 (arr_get (is_lens ist))
    /\ cells s6a_segs M (S + 808) 2 2 288 (arr_get (is_work ist))
    /\ cells s6a_segs M (S + 1384) 4 4 1444 (arr_get (is_codes ist))
    /\ cells s6a_segs M W 1 1 WN (arr_get win)
    /\ cells s6a_segs M NIN 1 1 NN (arr_get (arr_of_list bytes))
    /\ cell s6a_segs M CP 8 INP /\ cell s6a_segs M (CP + 8) 4 (zlength (snd ic))
    /\ cell s6a_segs M (CP + 12) 4 (if fst ic then 1 else 0)
    /\ cell s6a_segs M (CP + 16) 8 (ZArmsGen.ibo_total oc) /\ cell s6a_segs M (CP + 24) 8 (ZArmsGen.ibo_calls oc)
    /\ cell s6a_segs M (CP + 32) 4 (ZArmsGen.ibo_stopped oc) /\ cell s6a_segs M (CP + 40) 8 (ZArmsGen.ibo_h oc)
    /\ (fst ic = false -> cells s6a_segs M INP 1 1 INN (arr_get (arr_of_list (snd ic))))
    /\ cell s6a_segs M (FA + 432) 8 CP
    /\ (forall r o, In (r, o) ib_saved -> cell s6a_segs M (sp - IB_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    /\ mapped M FA (sp - FA) /\ mapped M NF IB_NFR /\ mapped M (shadow_of NF) 8 /\ mapped M ZP 112
    /\ mapped M S 7176 /\ mapped M W WN /\ mapped M CP 48 /\ mapped M (CSP - IB_CSTK) IB_CSTK
    /\ cell s6a_segs M A_SHGOT 8 A_SHVAR /\ cell s6a_segs M A_SHVAR 8 SHB
    /\ shz0 s6a_segs M S 7176 /\ shz0 s6a_segs M ZP 112 /\ shz0 s6a_segs M CP 48 /\ shz s6a_segs M W WN
    /\ (0 < INN -> shz s6a_segs M INP INN) /\ (0 < NN -> shz s6a_segs M NIN NN)
    /\ shz0 s6a_segs M IB_LENFIX 2048 /\ shz0 s6a_segs M IB_DISTFIX 128 /\ shz s6a_segs M IB_ORDER 38
    /\ StackA.stk_shz0 s6a_segs M CSP IB_CSTK
    /\ RtCellsA.rt_cellsA M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M
    /\ Callee6a.asan_win M W WN /\ (0 < INN -> Callee6a.asan_win M INP INN) /\ (0 < NN -> Callee6a.asan_win M NIN NN).

  (** the six ranges ib_entry_b writes *)
  Definition ib_ent6 : franges :=
    [(FA, 472); (NF, 40); (shadow_of NF, 8); (ZP + 48, 8); (S + 8, 8); (S + 76, 4)].

  Lemma ib_entryA : forall (M : word -> option byte) (R : bvmap 5 word) (ist : inflate_state) (win : arr)
      (in_null : bool) (bytes : list Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
    (* zlib 1.4 (unit-d           ): IbEntA4a's registers at + 0x80 *)
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 10 = zw NF ->
    getr R 18 = zw AddrA.f_ib_out -> getr R 20 = zw CP -> getr R 22 = zw ZP -> getr R 25 = zw SHB ->
    getr R 26 = zw AddrA.f_ib_in -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    (in_null = true <-> NIN = 0) -> NN = zlength bytes -> INN = zlength (snd ic) -> WN = 32768 ->
    ib_start_ok ist win in_null bytes ic oc -> ib_callmemA M ist win bytes ic oc ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_ret0) M s6a_rom) (mkst R' (zw pcb_disp) M' s6a_rom)
      /\ IBMEM v (ib_start ist win in_null bytes ic oc) NIN M'
      /\ IBHEAD v (b_w (ib_start ist win in_null bytes ic oc)) R'
      /\ IBVARS v (b_w (ib_start ist win in_null bytes ic oc)) R'
      /\ cell s6a_segs M' (FA + 392) 8 (ir_left (w_r (b_w (ib_start ist win in_null bytes ic oc))))
      /\ getr R' 1 = getr R 1
      /\ agree_out ib_ent6 M M' /\ (forall x : word, M x <> None -> M' x <> None).
  Proof.
    intros M R ist win in_null bytes ic oc H2 H8 H9 H10 H18 H20 H22 H25 H26 H3 H4 HN HNN HINN HWN SO CM.
    pose proof SO as (A1 & A2 & A3 & AR & Ws & Wn & Sn & Wl & Wb & Nb & N1 & Fb & Fi & In & Il & Ot & Oc & Oh & St).
    destruct CM as (Mrod & CZS & CZN & CZA & CWS & CWP & CWN & CSN & CL & CWk & CC & CWin & CIn & CI0 & CI8 & CI12
                    & CT & CCa & CSt & CH & CINP & C432 & SV & MF & MN & MSN & MZ & MS & MW & MC & MCs
                    & SG & SVr & ShS & ShZ & ShC & ShW & ShI & ShN & ShL & ShD & ShO & ShK & RT & MI & AWW & AWI & AWN).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CQ1 & CQ2 & CQ3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (NI1 & NI2 & NI3 & NI4).
    pose proof (bx_am v C) as (Am_C & Am_F0 & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_NI & Am_L & Am_D & Am_O & _ & _).
    pose proof (bx_d_fN v C) as DfN0. pose proof (bx_d_fC v C) as DfC0. pose proof (bx_d_NC v C) as DNC0.
    pose proof (bx_d_ZS v C) as DZS. pose proof (bx_d_ZC v C) as DZC. pose proof (bx_d_ZW v C) as DZW.
    pose proof (bx_d_SC v C) as DSC. pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_CW v C) as DCW.
    pose proof (bx_d_IZ v C) as DIZ. pose proof (bx_d_IS v C) as DIS. pose proof (bx_d_IC v C) as DIC.
    pose proof (bx_d_IW v C) as DIW. pose proof (bx_d_NZ v C) as DNZ. pose proof (bx_d_NS v C) as DNS.
    pose proof (bx_d_NC' v C) as DNCp. pose proof (bx_d_NW v C) as DNW.
    pose proof (bx_o_Z v C) as OZ. pose proof (bx_o_C v C) as OC. pose proof (bx_o_S v C) as OS. pose proof (bx_o_W v C) as OW.
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    assert (Ei : AddrA.img_hi = (addr! AddrA.img_hi)) by reflexivity.
    assert (EG : A_SHGOT = (addr! A_SHGOT)) by reflexivity. assert (EV : A_SHVAR = (addr! A_SHVAR)) by reflexivity.
    unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    rewrite CSPe in *.
    change (hid (0 < NN -> 0 < NIN)) in NI4.
    hide_disj.
    (* the call's ranges against the frame [FA, sp) and `next`'s frame, as intervals *)
    assert (DfZ : ZP + 112 <= FA \/ sp <= ZP).
    { pose proof (iv_apart ZP 112 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))); lia))). lia. }
    assert (DfS : S + 7176 <= FA \/ sp <= S).
    { pose proof (iv_apart S 7176 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sS v C x Hx))); lia))). lia. }
    assert (DfC : CP + 48 <= FA \/ sp <= CP).
    { pose proof (iv_apart CP 48 FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sC v C x Hx))); lia))). lia. }
    assert (DfW : W + WN <= FA \/ sp <= W).
    { pose proof (iv_apart W WN FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sW v C x Hx))); lia))). lia. }
    assert (DfI : INN = 0 \/ INP + INN <= FA \/ sp <= INP).
    { destruct (Z.eq_dec INN 0) as [E|E]; [left; exact E| right].
      pose proof (iv_apart INP INN FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sI v C x Hx))); lia))). lia. }
    assert (DfNI : NN = 0 \/ NIN + NN <= FA \/ sp <= NIN).
    { destruct (Z.eq_dec NN 0) as [E|E]; [left; exact E| right].
      pose proof (iv_apart NIN NN FA (sp - FA) ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj1 (proj2 (bx_d_sN v C x Hx))); lia))). lia. }
    assert (DNZ' : ZP + 112 <= NF \/ NF + 64 <= ZP).
    { pose proof (iv_apart ZP 112 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sZ v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNS' : S + 7176 <= NF \/ NF + 64 <= S).
    { pose proof (iv_apart S 7176 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sS v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNC' : CP + 48 <= NF \/ NF + 64 <= CP).
    { pose proof (iv_apart CP 48 NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sC v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNW' : W + WN <= NF \/ NF + 64 <= W).
    { pose proof (iv_apart W WN NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sW v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNI' : INN = 0 \/ INP + INN <= NF \/ NF + 64 <= INP).
    { destruct (Z.eq_dec INN 0) as [E|E]; [left; exact E| right].
      pose proof (iv_apart INP INN NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sI v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    assert (DNN' : NN = 0 \/ NIN + NN <= NF \/ NF + 64 <= NIN).
    { destruct (Z.eq_dec NN 0) as [E|E]; [left; exact E| right].
      pose proof (iv_apart NIN NN NF 64 ltac:(lia) ltac:(lia)
                    (fun x Hx => ltac:(pose proof (proj2 (proj2 (bx_d_sN v C x Hx))); unfold IB_NFR in *; lia))). lia. }
    hide_disj.
    (* the client ranges against `next`'s shadow bytes: client memory is outside the shadow region *)
    set (shN := shadow_of NF) in *.
    assert (ShNb : 2147450880 <= shN /\ shN + 8 <= 17594333495296).
    { unfold shN, shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. clear - CNF1 CNF2 Ei. Z.div_mod_to_equations. lia. }
    assert (AmF : amem_rng FA 472) by (apply (amem_sub FA (sp - FA)); [exact Am_F0 | lia | lia | lia]).
    assert (AmN40 : amem_rng NF 40) by (apply (amem_sub NF 64); [exact Am_N | lia | lia | lia]).
    assert (AmZ48 : amem_rng (ZP + 48) 8) by (apply (amem_sub ZP 112); [exact Am_Z | lia | lia | lia]).
    assert (AmS8 : amem_rng (S + 8) 8) by (apply (amem_sub S 7176); [exact Am_S | lia | lia | lia]).
    assert (AmS64 : amem_rng (S + 76) 4) by (apply (amem_sub S 7176); [exact Am_S | lia | lia | lia]).
    (* a shadow fact's bytes miss all six ranges *)
    assert (DJS : forall P len, 0 < len -> amem_rng P len -> (P + len <= NF \/ NF + 64 <= P) ->
              disj_franges ib_ent6 (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len Hl HP HD. unfold ib_ent6.
      assert (HP0 : 0 <= P) by (unfold amem_rng, SHB, HIGHMEM_LO in HP; lia).
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmF HP Hl)|].
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmN40 HP Hl)|].
      apply disj_cons; [exact (sh_nf_apart NF P len CNF3 HP0 Hl ltac:(lia) HD)|].
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmZ48 HP Hl)|].
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmS8 HP Hl)|].
      apply disj_cons; [exact (shadow_rng_apart _ _ P len AmS64 HP Hl)|].
      apply disj_nil. }
    (* the client ranges' layouts, unfolded and hidden, for the client cells against shN *)
    assert (AmZ' : (0 <= ZP /\ ZP + 112 <= 2147450880) \/ (17594333495296 <= ZP /\ ZP + 112 <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; exact Am_Z).
    assert (AmS' : (0 <= S /\ S + 7176 <= 2147450880) \/ (17594333495296 <= S /\ S + 7176 <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_S; exact Am_S).
    assert (AmC' : (0 <= CP /\ CP + 48 <= 2147450880) \/ (17594333495296 <= CP /\ CP + 48 <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_P; exact Am_P).
    assert (AmW' : (0 <= W /\ W + WN <= 2147450880) \/ (17594333495296 <= W /\ W + WN <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_W; exact Am_W).
    assert (AmI' : (0 <= INP /\ INP + INN <= 2147450880) \/ (17594333495296 <= INP /\ INP + INN <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_I; exact Am_I).
    assert (AmNI' : (0 <= NIN /\ NIN + NN <= 2147450880) \/ (17594333495296 <= NIN /\ NIN + NN <= 2 ^ 47))
      by (unfold amem_rng, SHB, HIGHMEM_LO in Am_NI; exact Am_NI).
    assert (AmF' : 17594333495296 <= FA - 16384).
    { pose proof (bx_CShi v C) as CShi. rewrite CSPe in CShi. unfold IB_CSTK, HIGHMEM_LO in CShi. lia. }
    assert (S8 : S mod 8 = 0) by (clear - CS3; Z.div_mod_to_equations; lia).
    hide_disj.
    (* the entry's walks *)
    destruct (ib_entry_b v C RNG FP M R NIN NN W (is_wsize ist) H2 H8 H9 H10 H18 H20 H22 H25 H26
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ShZ ShS CZS CZN CZA CWP CWS C432 MF MN MSN MZ MS)
      as (R' & M' & MS1 & R'2 & R'8 & R'9 & R'23 & R'25 & R'22 & R'26 & R'19 & R'27 & R'18 & R'21 & R'12 & R'1 & R'3
          & R'4 & FS & C392 & CSHN & CNX & CS8 & CS12 & CS64 & CZ48 & AG & GR).
    fold shN in AG.
    exists R', M'. split; [exact MS1|].
    assert (Ehave : (if NIN =? 0 then 0 else NN) = (if in_null then 0 else zlength bytes)).
    { destruct in_null.
      - rewrite (proj1 HN eq_refl). reflexivity.
      - destruct (Z.eqb_spec NIN 0) as [E|E]; [| exact HNN].
        apply (proj2 HN) in E. discriminate E. }
    rewrite Ehave in R'21.
    assert (GRm : forall a n, mapped M a n -> mapped M' a n) by (intros a n Hm x Hx; apply GR, Hm, Hx).
    assert (WM : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.wmono s6a_segs M M')
      by exact (ShadowKitA.wmono_grow _ M M' GR).
    split.
    { unfold ib_start. cbv zeta.
      constructor; cbn [b_w b_i b_o w_s w_c w_r is_mode is_last is_wsize is_whave is_window is_lens is_work is_codes
                        is_wnext is_sane ir_next ir_have ir_put ic_input ic_msg iset_whave iset_last iset_mode
                        iset_window]; try rewrite CSPe.
      - (* bm_rod *)
        intros x Hx. rewrite (AG x); [exact (Mrod x Hx)|]. unfold RODA_LO, RODA_HI in *.
        cbn [in_franges]. assert (E1 : AddrA.seg1_hi <= (addr! AddrA.img_hi)) by (vm_compute; congruence). lia.
      - exact CS8.
      - exact CS12.
      - ctr AG CWS.
      - exact CS64.
      - ctr AG CWP.
      - cstr AG CWin.
      - intros j Hj. cbv beta. replace (NIN + 0 + 1 * j) with (NIN + 1 * j) by lia. replace (0 + j) with j by lia.
        assert (Hj' : 0 <= j < NN).
        { destruct in_null; [cbn in Hj; lia | rewrite HNN; exact Hj]. }
        assert (NN0 : 0 < NN) by lia.
        eapply cell_agree_out; [exact AG | disjL | lia | lia | exact (CIn j Hj')].
      - replace (NIN + 0) with NIN by lia. exact CNX.
      - (* bm_put (zlib 1.4): frame 296 holds some value; the entry does not write it *)
        apply cell_of_mapped8; [lia | lia | intros x Hx; apply GR, MF; lia].
      - split; [destruct in_null; [lia | apply zlength_nonneg]|].
        destruct in_null; [left; reflexivity|]. right; left. rewrite <- HNN. lia.
      - split; [ctr AG CI0|]. split; [ctr AG CI8|]. split; [ctr AG CI12|]. split; [ctr AG CT|].
        split; [ctr AG CCa|]. split; [ctr AG CSt|]. ctr AG CH.
      - intros Hf. split; [symmetry; exact HINN|].
        destruct (Z.eq_dec INN 0) as [E0|E0].
        + intros i Hi. lia.
        + assert (II0 : 0 < INN) by lia. cstr AG (CINP Hf).
      - split; [exists 0; exact CZ48| ctr AG CZS].
      - intros E. exfalso. unfold TYPE, LEN in E. lia.
      - (* bm_fr: the save area past the writes, the slots from the walk *)
        split; [| exact FS].
        intros r o Hro. pose proof (SV r o Hro) as X. unfold IB_SAVE.
        assert (Ho : 472 <= o <= 568).
        { clear - Hro. unfold ib_saved in Hro. cbn [In] in Hro.
          repeat (destruct Hro as [Hro | Hro]; [inversion Hro; lia |]). destruct Hro. }
        eapply cell_agree_out; [exact AG | disjL | lia | lia | exact X].
      - (* bm_sh *)
        split; [ctr AG SG|]. split; [ctr AG SVr|].
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_S | unfold hid in DNS'; exact DNS'] | exact ShS]|].
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_Z | unfold hid in DNZ'; exact DNZ'] | exact ShZ]|].
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_P | unfold hid in DNC'; exact DNC'] | exact ShC]|].
        split.
        { eapply shz_agree; [lia | lia | exact AG | apply DJS; [lia | exact Am_W | unfold hid in DNW'; exact DNW'] | exact ShW]. }
        split.
        { intros II0. eapply shz_agree; [lia | lia | exact AG | apply DJS; [lia | exact Am_I |] | exact (ShI II0)].
          unfold hid in DNI'. lia. }
        split.
        { intros NN0. eapply shz_agree; [lia | lia | exact AG | apply DJS; [lia | exact Am_NI |] | exact (ShN NN0)].
          unfold hid in DNN'. lia. }
        assert (BLF : 0 <= IB_LENFIX /\ IB_LENFIX + 2048 <= (addr! AddrA.img_hi)) by (split; vm_compute; congruence).
        assert (BDF : 0 <= IB_DISTFIX /\ IB_DISTFIX + 128 <= (addr! AddrA.img_hi)) by (split; vm_compute; congruence).
        assert (BOR : 0 <= IB_ORDER /\ IB_ORDER + 38 <= (addr! AddrA.img_hi)) by (split; vm_compute; congruence).
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_L | lia] | exact ShL]|].
        split; [eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_D | lia] | exact ShD]|].
        split; [eapply shz_agree; [lia | lia | exact AG | apply DJS; [lia | exact Am_O | lia] | exact ShO]|].
        split; [exact CSHN|].
        unfold StackA.stk_shz0 in *. unfold IB_CSTK. rewrite CSPe.
        eapply shz0_agree; [exact AG | apply DJS; [lia | exact Am_C |] | exact ShK].
        unfold hid in DNC0. lia.
      - exact (GRm _ _ MF).
      - exact (GRm _ _ MN).
      - exact (GRm _ _ MZ).
      - exact (GRm _ _ MS).
      - exact (GRm _ _ MW).
      - exact (GRm _ _ MC).
      - exact (GRm _ _ MCs).
      - (* bm_arrs *)
        unfold ibarrs. cbn [w_s is_lens is_work is_codes is_wnext is_sane iset_whave iset_last iset_mode iset_window].
        destruct AR as (AR1 & AR2 & AR3).
        split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
        split; [cstr AG CL|]. split; [cstr AG CWk|]. split; [cstr AG CC|].
        split; [exact AR1|]. split; [exact AR2|]. split; [exact AR3|].
        split; [ctr AG CWN|]. ctr AG CSN.
      - (* bm_rt *)
        apply (IbRt6a.rt_cellsA_agree _ M M' AG); [| exact RT].
        intros x Hx Hin. cbn [in_franges] in Hin. lia.
      - (* bm_inv *)
        apply (IbRt6a.mem_inv_agree _ M M' AG); [| exact MI].
        intros x Hx. cbn [in_franges] in Hx.
        destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]].
        + apply MF. lia.
        + apply MN. lia.
        + apply MSN. lia.
        + apply MZ. lia.
        + apply MS. lia.
        + apply MS. lia.
      - (* bm_awin *)
        assert (AWT : forall P n, Callee6a.asan_win M P n -> Callee6a.asan_win M' P n).
        { intros P n (Ha & Hn & RLO & RHI & R1 & R2 & R3 & R4 & Hw). split; [exact Ha|]. split; [exact Hn|].
          exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
          unfold ShadowWrA.shw in *. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.wr_at_transport _ _ _ _ _ Hw WM). }
        split; [exact (AWT _ _ AWW)|]. split; [intros II0; exact (AWT _ _ (AWI II0)) | intros NN0; exact (AWT _ _ (AWN NN0))]. }
    split.
    { unfold IBHEAD, IBFIX, ib_start. cbv zeta. cbn [b_w w_r w_s ir_left is_wsize iset_whave iset_last iset_mode
                                                     iset_window].
      rewrite CSPe. rewrite H3 in R'3. rewrite H4 in R'4.
      split; [| split; [exact R'26 | exact R'19]].
      split; [exact R'2|]. split; [exact R'8|]. split; [exact R'9|]. split; [exact R'23|]. split; [exact R'25|].
      split; [exact R'3|]. split; [exact R'4 | exact R'22]. }
    split.
    { unfold IBVARS, ib_start. cbv zeta. cbn [b_w w_r ir_hold ir_bits ir_have ir_put].
      split; [exact R'27|]. split; [exact R'18|]. split; [exact R'21|]. replace (W + 0) with W by lia. exact R'12. }
    split.
    { unfold ib_start. cbv zeta. cbn [b_w w_r ir_left w_s is_wsize iset_whave iset_last iset_mode iset_window].
      exact C392. }
    split; [exact R'1|]. split; [exact AG | exact GR].
  Qed.
End EntA.
End FXG.
