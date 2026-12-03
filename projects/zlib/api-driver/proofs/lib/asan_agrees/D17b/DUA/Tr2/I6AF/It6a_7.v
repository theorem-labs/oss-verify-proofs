(*                             speed edition (proof only, statements SAME): blk_FS's run by a text-local symexF_open (one sentence per assertion), a text-local #[local] symexF_acc_hook0 fast path, keep_arith / empty-context fast paths before bval's mlia and slot_adds' side lias (the originals kept as the last alternatives), and blk_FS's destruct ty slot sentence one case per sentence; c13 worst sentence 0.90 s u, was 7.24 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's type switch (            +0x57c, CODES +0x5c4 / LENS +0x588 /
   DISTS +0xa78) and the fill set-up (+0x5dc .. +0x630), ending in the main loop's invariant: the kept registers [KMb]
   (KCb without s8 / s9, plus a3 = root and a4 = max), the loop state's registers [MSR] (t6 = sym, t0 = drop,
   s8 = huff, a5 = len, t5 = the table pointer of next) and the frame slots [SVM] of s1 that the loop reads (the
   DISTS / LENS flags, shadow_of (&table), used, base, extra, mask, low, match, 1 << curr). Plus the slot-store
   lemmas of ITMEM's fcells (a new slot, a slot replaced in place) and the reordering of the slot list. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA It6a_1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed. *)
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.

Lemma bytes8_eq : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 -> Z_to_le_bytes 8 a = Z_to_le_bytes 8 b.
Proof. intros a b H. rewrite <- (Z_to_le_bytes_mod64 8 a), <- (Z_to_le_bytes_mod64 8 b) by lia. rewrite H. reflexivity. Qed.

(** the slot lists as booleans: offsets inside s1 + 8 .. s1 + 120; a new 8-byte slot at o misses every slot; a slot
    replaced at o: the one at o is 8 bytes, the others miss it *)
Definition svin_b (SV : list (Z * nat * Z)) : bool :=
  forallb (fun e => let '(o, w, _) := e in (8 <=? o) && (o + Z.of_nat w <=? 120)) SV.
Definition sv_miss (SV : list (Z * nat * Z)) (o : Z) : bool :=
  forallb (fun e => let '(o', w', _) := e in (o' + Z.of_nat w' <=? o) || (o + 8 <=? o')) SV.
Definition sv_okrep (SV : list (Z * nat * Z)) (o : Z) : bool :=
  forallb (fun e => let '(o', w', _) := e in if o' =? o then Nat.eqb w' 8 else (o' + Z.of_nat w' <=? o) || (o + 8 <=? o'))
    SV.
Definition svrep (SV : list (Z * nat * Z)) (o v : Z) : list (Z * nat * Z) :=
  map (fun e => let '(o', w', x) := e in if o' =? o then (o', w', v) else (o', w', x)) SV.

Lemma SVin_b : forall SV, svin_b SV = true -> SVin SV.
Proof.
  intros SV H e He. unfold svin_b in H. rewrite forallb_forall in H. specialize (H e He).
  destruct e as [[o w] x]. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

(** the static tables' addresses (AddrA), and the slot values the type switch stores *)
Definition LBASE_A : Z := AddrA.d_inflate_table__lbase.
Definition LEXT_A : Z := AddrA.d_inflate_table__lext.
Definition DBASE_A : Z := AddrA.d_inflate_table__dbase.
Definition DEXT_A : Z := AddrA.d_inflate_table__dext.
Definition dflA (ty : codetype) : Z := match ty with DISTS => 1 | _ => 0 end.
Definition lflA (ty : codetype) : Z := match ty with LENS => 1 | _ => 0 end.
(* zlib 1.4 (                 ): CODES stores 0 for base / extra (never read: work[sym] < match there); slot 40
   holds extra, slot 48 base; match stays in t4 through the switch and is stored to slot 72 by the fill set-up *)
Definition BSA (S : Z) (ty : codetype) : Z := match ty with CODES => 0 | LENS => LBASE_A | DISTS => DBASE_A end.
Definition EXA (S : Z) (ty : codetype) : Z := match ty with CODES => 0 | LENS => LEXT_A | DISTS => DEXT_A end.

(** the body's entry slots (88 = &table, 112 = F), and the type switch's four stores, last first *)
Definition SV0 (S F : Z) : list (Z * nat * Z) := [(88, 8%nat, S + 160); (112, 8%nat, F)].
Definition TSV (S : Z) (ty : codetype) : list (Z * nat * Z) :=
  match ty with
  | CODES => [(16, 8%nat, 0); (40, 8%nat, 0); (48, 8%nat, 0); (8, 8%nat, 0)]
  | LENS => [(16, 8%nat, 1); (48, 8%nat, LBASE_A); (40, 8%nat, LEXT_A); (8, 8%nat, 0)]
  | DISTS => [(8, 8%nat, 1); (48, 8%nat, DBASE_A); (40, 8%nat, DEXT_A); (16, 8%nat, 0)]
  end.

(** the main loop's slots: used, low (the register value: -1 for the model's 4294967295) and 1 << curr vary *)
Definition SVM (S F root : Z) (ty : codetype) (used low fill : Z) : list (Z * nat * Z) :=
  [(8, 8%nat, dflA ty); (16, 8%nat, lflA ty); (24, 8%nat, (S + 160) / 2 ^ 3 + 2147450880); (32, 8%nat, used);
   (40, 8%nat, EXA S ty); (48, 8%nat, BSA S ty); (56, 8%nat, 2 ^ root - 1); (64, 8%nat, low);
   (72, 8%nat, it_match ty); (80, 8%nat, fill); (88, 8%nat, S + 160); (112, 8%nat, F)].
Definition lowv (l : Z) : Z := if l =? 4294967295 then -1 else l.

(** the main loop's kept registers: sp, s1, s3 = pb, s4 = SHB, s5 = work, s6 = lens + 2 lo, s7 = count, s11 = F,
    a3 = root, a4 = max, a2 = the shadow byte's address of *bits (set at +0x1e0, read again at the write-back) *)
Definition KMb (spb s1 pb S lo F root max : Z) (v8 v18 v26 v3 v4 : word) (regs : bvmap 5 word) : Prop :=
  getr regs 2 = zw spb /\ getr regs 9 = zw s1 /\ getr regs 19 = zw pb /\ getr regs 20 = zw SHB
  /\ getr regs 21 = zw (S + 808) /\ getr regs 22 = zw (S + 168 + 2 * lo) /\ getr regs 23 = zw (F + 32)
  /\ getr regs 27 = zw F /\ getr regs 13 = zw root /\ getr regs 14 = zw max
  /\ getr regs 12 = zw (pb / 2 ^ 3 + 2147450880)
  (* s0, s2, s10: the epilogue's frame pointer, fake frame, shadow of F; gp, tp: kept for the caller; the body never
     writes them *)
  /\ getr regs 8 = v8 /\ getr regs 18 = v18 /\ getr regs 26 = v26 /\ getr regs 3 = v3 /\ getr regs 4 = v4.
Definition kmb_list : list reg := [2; 9; 19; 20; 21; 22; 23; 27; 13; 14; 12; 8; 18; 26; 3; 4]%bv.
Definition kmb_kept (L : list reg) : bool := forallb (fun k => negb (reg_in k L)) kmb_list.

Lemma KMb_frame : forall spb s1 pb S lo F root max v8 v18 v26 v3 v4 regs R L,
  kmb_kept L = true -> KMb spb s1 pb S lo F root max v8 v18 v26 v3 v4 regs ->
  (forall r : reg, reg_in r L = false -> getr R r = getr regs r) -> KMb spb s1 pb S lo F root max v8 v18 v26 v3 v4 R.
Proof.
  intros spb s1 pb S lo F root max v8 v18 v26 v3 v4 regs R L HL HK Hfr.
  unfold kmb_kept, kmb_list in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KMb in *.
  repeat match goal with |- _ /\ _ => split end;
  match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto.
Qed.

(** the loop state's registers: t6 = sym, a7 = drop (1.4; t0 at 1.3.1), s8 = huff, a5 = len, t5 = the address of
    next *)
Definition MSR (S : Z) (st : ItSt) (regs : bvmap 5 word) : Prop :=
  getr regs 31 = zw (t_sym st) /\ getr regs 17 = zw (t_drop st) /\ getr regs 24 = zw (t_huff st)
  /\ getr regs 15 = zw (t_len st) /\ getr regs 30 = zw (S + 1384 + 4 * t_next st).
(** 1.4: match lives in t4 at the loop head (reloaded from slot 72 after the fill loop) *)
Definition MTR (ty : codetype) (regs : bvmap 5 word) : Prop := getr regs 29 = zw (it_match ty).

(** it_not_enough at the root: LENS / DISTS refuse root > 9 *)
Lemma ne_root : forall ty root, 1 <= root <= 15 ->
  it_not_enough ty (itm_used root) = match ty with CODES => false | _ => 9 <? root end.
Proof.
  intros ty root Hr. rewrite itm_used_pow2 by lia.
  assert (P1 : root <= 9 -> 2 ^ root <= 512) by (intros; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (P2 : 10 <= root -> 1024 <= 2 ^ root) by (intros; change 1024 with (2 ^ 10); apply Z.pow_le_mono_r; lia).
  destruct ty; cbn [it_not_enough]; [reflexivity | |]; unfold ENOUGH_LENS, ENOUGH_DISTS;
    destruct (Z.ltb_spec 9 root) as [Hg|Hg]; [apply Z.ltb_lt | apply Z.ltb_ge | apply Z.ltb_lt | apply Z.ltb_ge];
    first [specialize (P2 ltac:(lia)) | specialize (P1 ltac:(lia))]; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition itC7 : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrA.f_inflate_table + 0x630)); (addr! (AddrA.f_inflate_table + 0xac4))] [].
Definition itC7f : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_table + 0x684))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC2 := (KCb spb s1 pb S lo (codes * 4294967296) F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac kcb_destr HK := destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
(*     (2) /      (           , proof only): fast paths for whole-context lia / mlia side goals. is_arithZ / keep_arith
   after            's                 (keep only the Z-arithmetic Prop facts); kq_clear empties the context;
   keep_arith_nodiv also drops the facts with a division or modulo (Z.to_euclidean_division_equations generalizes every
   one of them). Each use keeps the original tactic as its LAST alternative, so every goal it closed is still closed. *)
Local Ltac kq_clear := let X := fresh "kq" in pose proof I as X; clear - X.
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac keep_arith_nodiv :=
  keep_arith;
  repeat match goal with
         | H : context [Z.div _ _] |- _ => clear H
         | H : context [Z.modulo _ _] |- _ => clear H
         end.
Local Ltac slia := first [ solve [ keep_arith; lia ] | lia ].
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
(* a read of a cell the context holds, at an address lia equates *)
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.

(** an 8-byte store into s1's frame keeps ITMEM but its slot list *)
Lemma ITM_slot_frame : forall CB m cnt wk tb nxt bt SV o v SV',
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> 8 <= o -> o + 8 <= 120 ->
  fcells s6a_segs s1 (wbytes m (zw (s1 + o)) (Z_to_le_bytes 8 v)) SV' ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw (s1 + o)) (Z_to_le_bytes 8 v)) cnt wk tb nxt bt SV'.
Proof.
  intros CB m cnt wk tb nxt bt SV o v SV' H Ho1 Ho2 HF'.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  assert (Hlen : length (Z_to_le_bytes 8 v) = 8%nat) by apply length_Z_to_le_bytes.
  unfold ITMEM. split.
  { apply agree_out_wbytes; [exact AG | lia | rewrite Hlen; lia |]. rewrite Hlen. unfold ITW.
    do 6 apply sub_franges_later. apply sub_franges_here; lia. }
  split; [intros x Hx; apply wbytes_grows; apply GR; exact Hx|].
  split; [apply cells_write_other; [exact Cw | ..]; rewrite ?Hlen; lia|]. split; [exact Lw|]. split; [exact Bw|].
  split; [apply cells_write_other; [exact Ct | ..]; rewrite ?Hlen; lia|]. split; [exact Lt|]. split; [exact Bt|].
  split; [apply cells_write_other; [exact Cc | ..]; rewrite ?Hlen; lia|]. split; [exact Lc|]. split; [exact Bc|].
  split; [apply cell_write_other; [exact Cn | ..]; rewrite ?Hlen; lia|].
  split; [apply cell_write_other; [exact Cb | ..]; rewrite ?Hlen; lia|].
  exact HF'.
Qed.

(** a new slot (the store's address and bytes up to equality, as symex states them) *)
Lemma ITM_slot_add : forall CB m cnt wk tb nxt bt SV o v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> a = s1 + o -> bs = Z_to_le_bytes 8 v ->
  svin_b SV = true -> sv_miss SV o = true -> 8 <= o -> o + 8 <= 120 ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb nxt bt ((o, 8%nat, v) :: SV).
Proof.
  intros CB m cnt wk tb nxt bt SV o v a bs H -> -> HSV Hm Ho1 Ho2.
  apply (ITM_slot_frame CB m cnt wk tb nxt bt SV o v); [exact H | lia | lia |].
  pose proof H as H'. destruct H' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  apply SVin_b in HSV.
  apply Forall_cons; [apply cell_write_same; lia|].
  unfold fcells, sv_miss in *. rewrite Forall_forall in Fs |- *. rewrite forallb_forall in Hm.
  intros [[o' w] x] Hin. specialize (Fs _ Hin). specialize (HSV _ Hin). specialize (Hm _ Hin). cbv beta iota in Fs, HSV, Hm |- *.
  apply orb_true_iff in Hm. rewrite !Z.leb_le in Hm.
  apply cell_write_other; [exact Fs | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia].
Qed.

(** a slot replaced in place *)
Lemma ITM_slot_rep : forall CB m cnt wk tb nxt bt SV o v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> a = s1 + o -> bs = Z_to_le_bytes 8 v ->
  svin_b SV = true -> sv_okrep SV o = true -> 8 <= o -> o + 8 <= 120 ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb nxt bt (svrep SV o v).
Proof.
  intros CB m cnt wk tb nxt bt SV o v a bs H -> -> HSV Hm Ho1 Ho2.
  apply (ITM_slot_frame CB m cnt wk tb nxt bt SV o v); [exact H | lia | lia |].
  pose proof H as H'. destruct H' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  apply SVin_b in HSV.
  unfold fcells, svrep, sv_okrep in *. rewrite Forall_forall in Fs |- *. rewrite forallb_forall in Hm.
  intros e Hin. apply in_map_iff in Hin as ([[o' w] x] & <- & Hin).
  specialize (Fs _ Hin). specialize (HSV _ Hin). specialize (Hm _ Hin). cbv beta iota in Fs, HSV, Hm |- *.
  destruct (Z.eqb_spec o' o) as [->|Hne].
  - apply Nat.eqb_eq in Hm. subst w. apply cell_write_same; lia.
  - apply orb_true_iff in Hm. rewrite !Z.leb_le in Hm.
    apply cell_write_other; [exact Fs | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia].
Qed.

(** the slot list up to inclusion; the count bound weakened *)
Lemma ITM_incl : forall CB m cnt wk tb nxt bt SV SV',
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> incl SV' SV -> ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV'.
Proof.
  intros CB m cnt wk tb nxt bt SV SV' H Hi.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  unfold ITMEM. repeat (split; [assumption|]).
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros e He. apply Fs. apply Hi. exact He.
Qed.
Lemma ITM_cb : forall CB CB' m cnt wk tb nxt bt SV, CB <= CB' ->
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> ITMEM M0 S pb F s1 CB' m cnt wk tb nxt bt SV.
Proof.
  intros CB CB' m cnt wk tb nxt bt SV Hle H.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  unfold ITMEM. repeat (split; [assumption|]). split; [intros i Hi; specialize (Bc i Hi); lia|].
  repeat (split; [assumption|]). exact Fs.
Qed.

(* a stored value up to mod 2 ^ 64 (sllw by a3 / addw / sext.w as symex states them) *)
Local Ltac bval :=
  apply bytes8_eq; rewrite ?zaluw_sll_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  first [reflexivity | solve [kq_clear; mlia] | solve [keep_arith_nodiv; mlia] | mlia].
(* the slot adds of a straight-line run, outermost store first *)
Local Ltac slot_adds HM :=
  lazymatch goal with
  | |- ITMEM _ _ _ _ _ _ (wbytes _ _ _) _ _ _ _ _ (_ :: _) =>
      eapply ITM_slot_add; [ slot_adds HM | slia | bval | reflexivity | reflexivity | slia | slia ]
  | |- _ => exact HM
  end.

(** the type switch at 1.4, +0x57c: CODES / LENS / DISTS set the flags, extra (slot 40), base (slot 48) and leave
    a1 = &table (read from slot 88) and t4 = match for the fill set-up (+0x630); LENS and DISTS with root > 9 return 1
    (+0xac4) before any store *)
Lemma blk_TS : forall ty root m cnt wk tb nxt bt regs,
  cty = Callee6i.cty6 ty -> KC2 regs -> getr regs 13 = zw root -> 1 <= root <= 15 ->
  IM m cnt wk tb nxt bt (SV0 S F) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom)
                 (mkst R (if it_not_enough ty (itm_used root) then ((waddr! (AddrA.f_inflate_table + 0xac4)) : word)
                          else ((waddr! (AddrA.f_inflate_table + 0x630)) : word)) m' s6a_rom)
   /\ KC2 R
   /\ (it_not_enough ty (itm_used root) = true -> getr R 10 = zw 1
         /\ (IM m' cnt wk tb nxt bt (SV0 S F) \/ IM m' cnt wk tb nxt bt (TSV S ty ++ SV0 S F)))
   /\ (it_not_enough ty (itm_used root) = false -> IM m' cnt wk tb nxt bt (TSV S ty ++ SV0 S F)
         /\ getr R 11 = zw (S + 160) /\ MTR ty R)
   /\ (forall r, reg_in r [10; 11; 29]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros ty root m cnt wk tb nxt bt regs Hty HK H13 Hr HM.
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fs).
  assert (C88 : cell s6a_segs m (s1 + 88) 8 (S + 160)).
  { apply (fcells_get s6a_segs s1 m _ 88 8 (S + 160) Fs). cbn [SV0 In]. left. reflexivity. }
  rewrite (ne_root ty root Hr). pose proof HK as HK'. kcb_destr HK. unfold MTR.
  destruct ty; cbn [Callee6i.cty6] in Hty; subst cty; cbv beta iota; cbn [it_match].
  - cbn [TSV SV0 app].
    symexF s6a_segs itC7 20%nat [false; false; false] [RVal (EVar 34%nat)]
      [(24, ELit 0); (9, EVar 32%nat); (13, EVar 33%nat)]
      [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63)] NoRegions [s1; root; S + 160] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try cell_rd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-C" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [intros Hc; discriminate|].
    split; [intros _; split; [slot_adds HM|]; split; [rg HR (11%bv : reg) | rg HR (29%bv : reg)]|]. fr_weak Hfr.
  - destruct (Z.ltb_spec 9 root) as [Hg|Hg]; cbn [TSV SV0 app].
    + symexF s6a_segs itC7 20%nat [false; true; true] [RVal (EVar 34%nat)]
        [(24, ELit 1); (9, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63)] NoRegions [s1; root; S + 160] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-L1" G end.
      exists R; eexists; split; [exact Hms|].
      split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros _; split; [rg HR (10%bv : reg) | left; exact HM]|]. split; [intros Hc; discriminate|]. fr_weak Hfr.
    + symexF s6a_segs itC7 30%nat [false; true; false] [RVal (EVar 34%nat); RVal (EVar 34%nat)]
        [(24, ELit 1); (9, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63)] NoRegions [s1; root; S + 160] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try sh_sep. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-L0" G end.
      exists R; eexists; split; [exact Hms|].
      split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros Hc; discriminate|].
      split; [intros _; split; [unfold LBASE_A, LEXT_A; slot_adds HM|]; split; [rg HR (11%bv : reg) | rg HR (29%bv : reg)]|].
      fr_weak Hfr.
  - destruct (Z.ltb_spec 9 root) as [Hg|Hg]; cbn [TSV SV0 app].
    + symexF s6a_segs itC7 20%nat [true; true] NoReads [(24, ELit 2); (9, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16)] NoRegions [s1; root] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-D1" G end.
      exists R; eexists; split; [exact Hms|].
      split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros _; split; [rg HR (10%bv : reg) | left; exact HM]|].
      split; [intros Hc; discriminate|]. fr_weak Hfr.
    + symexF s6a_segs itC7 30%nat [true; false] [RVal (EVar 34%nat)]
        [(24, ELit 2); (9, EVar 32%nat); (13, EVar 33%nat)]
        [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63)] NoRegions [s1; root; S + 160] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x57c)) : word) m s6a_rom) R HR Hfr Hms.
      all: try side. all: try sh_sep. all: try cell_rd. all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-D0" G end.
      exists R; eexists; split; [exact Hms|].
      split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
      split; [intros Hc; discriminate|].
      split; [intros _; split; [unfold DBASE_A, DEXT_A; slot_adds HM|]; split; [rg HR (11%bv : reg) | rg HR (29%bv : reg)]|].
      fr_weak Hfr.
Qed.

(** the fill set-up at 1.4, +0x630 -> +0x684: shadow_of (&table) checked and kept in slot 24, next = *table, used =
    mask + 1 = 1 << root, match (t4) to slot 72, 1 << curr, low = -1; huff = sym = drop = 0. The loop state is the
    model's itm_st0 *)
Lemma blk_FS : forall ty root mx mn nx m cnt wk tb bt regs,
  KC2 regs -> getr regs 13 = zw root -> getr regs 14 = zw mx -> getr regs 15 = zw mn -> 1 <= root <= 15 ->
  getr regs 12 = zw (pb / 2 ^ 3 + 2147450880) ->
  getr regs 11 = zw (S + 160) -> MTR ty regs ->
  IM m cnt wk tb (S + 1384 + 4 * nx) bt (TSV S ty ++ SV0 S F) -> 0 <= nx < 1444 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x630)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_inflate_table + 0x684)) : word) m' s6a_rom)
   /\ KMb spb s1 pb S lo F root mx (getr regs 8) (getr regs 18) (getr regs 26) (getr regs 3) (getr regs 4) R
   /\ MSR S (itm_st0 mn nx root cnt tb wk) R /\ MTR ty R
   /\ IM m' cnt wk tb (S + 1384 + 4 * nx) bt (SVM S F root ty (itm_used root) (lowv 4294967295) (shl32 1 root))
   /\ (forall r, reg_in r [6; 7; 10; 17; 24; 25; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros ty root mx mn nx m cnt wk tb bt regs HK H13 H14 H15 Hr H12 H11 H29 HM Hnx.
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cn & _ & Fs).
  assert (Hmt : 0 <= it_match ty <= 257) by (destruct ty; cbn; lia).
  assert (P2 : 1 <= 2 ^ root <= 32768).
  { split; [change 1 with (2 ^ 0) | change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia. }
  pose proof HK as HK'. kcb_destr HK. unfold MTR in H29 |- *.
  change (shl32 1 root) with (itm_used root). rewrite itm_used_pow2 by lia.
  symexF_open s6a_segs itC7f 30%nat [false] [RVal (ELit 0); RVal (EVar 35%nat)]
    [(9, EVar 32%nat); (20, ELit 2147450880); (13, EVar 33%nat); (11, EVar 34%nat); (29, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^9)] NoRegions
    [s1; root; S + 160; S + 1384 + 4 * nx; it_match ty]
    NoVals F0 F0' RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x630)) : word) m s6a_rom) R HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try side. all: try sh_rd. all: try sh_sep. all: try cell_rd. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FS-LEFT" G end.
  exists R; eexists; split; [exact Hms|].
  split.
  { unfold KMb. repeat split; match goal with |- getr R ?k = _ => rewrite (Hfr k) by reflexivity end; first [assumption | reflexivity]. }
  split.
  { unfold MSR, itm_st0. cbn [t_sym t_drop t_huff t_len t_next].
    split; [rg HR (31%bv : reg)|]. split; [rg HR (17%bv : reg)|]. split; [rg HR (24%bv : reg)|].
    split; [rewrite (Hfr 15%bv) by reflexivity; exact H15 | rg HR (30%bv : reg)]. }
  split; [rewrite (Hfr 29%bv) by reflexivity; exact H29|].
  split; [|fr_weak Hfr].
  eapply (ITM_incl _ _ _ _ _ _ _
            ((64, 8%nat, -1) :: (80, 8%nat, 2 ^ root) :: (72, 8%nat, it_match ty) :: (56, 8%nat, 2 ^ root - 1)
               :: (32, 8%nat, 2 ^ root) :: (24, 8%nat, (S + 160) / 2 ^ 3 + 2147450880) :: (TSV S ty ++ SV0 S F))).
  { destruct ty.
    1: cbn [TSV SV0 app] in HM |- *; slot_adds HM.
    1: cbn [TSV SV0 app] in HM |- *; slot_adds HM.
    1: cbn [TSV SV0 app] in HM |- *; slot_adds HM. }
  unfold SVM, lowv. cbn [Z.eqb Pos.eqb].
  intros e He. cbn [In] in He.
  repeat match type of He with
         | _ \/ _ => destruct He as [He|He];
                     [ subst e; destruct ty; cbn [TSV SV0 app In dflA lflA BSA EXA it_match];
                       unfold LBASE_A, LEXT_A, DBASE_A, DEXT_A; repeat (first [left; reflexivity | right]) |]
         | False => contradiction
         end.
Qed.
End Walk.
End FXG.
