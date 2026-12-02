(*                             speed edition (proof only, statements SAME): blk_CLT's two-run sentence split by a text-local symexF_open (E1/SymEx2F.symexF word for word with its six assertions left open, closed one per sentence), plus a text-local #[local] symexF_acc_hook0 fast path for the access goals; c12 worst sentence 1.05 s u, was 6.0 *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's              (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's count loop (+0x15c .. +0x1e0,            ), on the body
   memory ITMEM (ItMemA): count[len]++ per symbol. Both shadow checks per trip are over shz0 ranges (lens in the
   state block, count in the frame), so each read is RVal (ELit 0) closed by sh_rd. The kept registers of the body
   are [KCb]. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItMemA.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition IT_CL0 : Z := (addr! (AddrA.f_inflate_table + 0x15c)).    (* count loop entry: codes = 0? *)
Definition IT_CLH : Z := (addr! (AddrA.f_inflate_table + 0x170)).    (* count loop head *)
Definition IT_CLX : Z := (addr! (AddrA.f_inflate_table + 0x1e0)).    (* after the loop: *bits *)
Definition itC1 : cfg := CFG [] [] [EVar 1%nat] [IT_CLH; IT_CLX] [].

(** the body's kept registers: sp, s1, s3 = pb, s4 = SHB, s5 = work, s6 = lens + 2 lo, s7 = count, s8 = type, s9 = codes *)
Definition KCb (spb s1 pb S lo codes F cty : Z) (regs : bvmap 5 word) : Prop :=
  getr regs 2 = zw spb /\ getr regs 9 = zw s1 /\ getr regs 19 = zw pb /\ getr regs 20 = zw SHB
  /\ getr regs 21 = zw (S + 808) /\ getr regs 22 = zw (S + 168 + 2 * lo) /\ getr regs 23 = zw (F + 32)
  /\ getr regs 24 = zw cty /\ getr regs 25 = zw codes /\ getr regs 27 = zw F.
Definition kcb_list : list reg := [2; 9; 19; 20; 21; 22; 23; 24; 25; 27]%bv.
Definition kcb_kept (L : list reg) : bool := forallb (fun k => negb (reg_in k L)) kcb_list.

Lemma KCb_frame : forall spb s1 pb S lo codes F cty regs R L,
  kcb_kept L = true -> KCb spb s1 pb S lo codes F cty regs ->
  (forall r : reg, reg_in r L = false -> getr R r = getr regs r) -> KCb spb s1 pb S lo codes F cty R.
Proof.
  intros spb s1 pb S lo codes F cty regs R L HL HK Hfr.
  unfold kcb_kept, kcb_list in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KCb in *.
  repeat match goal with |- _ /\ _ => split end;
  match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto.
Qed.

(** the model's counts stay below the number of symbols seen *)
Lemma itm_count_n_bound : forall n lens lo j, Z.of_nat n < 65536 ->
  0 <= arr_get (itm_count_k lens lo (Z.of_nat n)) j <= Z.of_nat n.
Proof.
  induction n as [|n IH]; intros lens lo j Hn.
  - rewrite itm_count_k_0 by lia. rewrite it_zero_count_spec. lia.
  - rewrite Nat2Z.inj_succ, <- Z.add_1_r, itm_count_k_step by lia. cbv zeta. rewrite arr_get_set.
    destruct (_ && _); [| specialize (IH lens lo j ltac:(lia)); lia].
    pose proof (IH lens lo (arr_get lens (lo + Z.of_nat n)) ltac:(lia)). rewrite wrap16_id by lia. lia.
Qed.
Lemma itm_count_k_bound : forall lens lo k, 0 <= k < 65536 -> forall j, 0 <= arr_get (itm_count_k lens lo k) j <= k.
Proof. intros lens lo k Hk j. pose proof (itm_count_n_bound (Z.to_nat k) lens lo j ltac:(lia)) as H. rewrite Z2Nat.id in H by lia. exact H. Qed.

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B. Let Hl15 := ib_l15 _ _ _ _ _ _ _ _ B.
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
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | idtac]
  end.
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

(* the frame slots s1 + 8 .. s1 + 120 *)
Definition SVin (SV : list (Z * nat * Z)) : Prop :=
  forall e, In e SV -> let '(o, w, _) := e in 8 <= o /\ o + Z.of_nat w <= 120.

(** CLT: one trip of the count loop, +0x170 -> +0x170 / +0x1e0 *)
Lemma blk_CLT : forall i m cnt wk tb nxt bt SV regs,
  KC regs -> IM m cnt wk tb nxt bt SV -> 0 <= i < codes ->
  getr regs 10 = zw (S + 168 + (lo + i) * 2) -> getr regs 13 = zw (S + 168 + (lo + i) * 2) -> getr regs 12 = zw (codes - i) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs (((waddr! (AddrA.f_inflate_table + 0x170)) : word)) m s6a_rom)
                               (mkst R (if codes - i =? 1 then ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) else ((waddr! (AddrA.f_inflate_table + 0x170)) : word)) m' s6a_rom)
   /\ m' = wbytes m (zw (F + 32 + 2 * arr_get lens (lo + i)))
                    (Z_to_le_bytes 2 (arr_get cnt (arr_get lens (lo + i)) + 1))
   /\ KC R /\ getr R 10 = zw (S + 168 + (lo + (i + 1)) * 2) /\ getr R 13 = zw (S + 168 + (lo + (i + 1)) * 2)
   /\ getr R 12 = zw (codes - (i + 1))
   /\ (forall r, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros i m cnt wk tb nxt bt SV regs HK HM Hi H10 H13 H12.
  pose proof (ITM_lens B _ _ _ _ _ _ _ HM) as Clens.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & ShC & ShO).
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & Cc & Lc & Bc & _).
  set (len := arr_get lens (lo + i)) in *. set (c := arr_get cnt len) in *.
  assert (Hlen : 0 <= len <= 15) by (subst len; pose proof (Hblens (lo + i) ltac:(lia)); pose proof (Hl15 i ltac:(lia)); lia).
  assert (Hc : 0 <= c < 32768) by (subst c; apply Bc; lia).
  pose proof HK as HK'. kcb_destr HK.
  destruct (Z.eqb_spec (codes - i) 1) as [E1|E1].
  2: symexF_open s6a_segs itC1 20%nat [false; false; true] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
        [(10, EVar 32%nat); (13, EVar 32%nat); (12, EVar 33%nat); (20, ELit 2147450880); (23, EVar 34%nat)]
        [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^63); (35%nat, 16); (36%nat, 2^15)] NoRegions
        [S + 168 + (lo + i) * 2; codes - i; F + 32; len; c] NoVals F0 F0' RNG
        (mkst regs (((waddr! (AddrA.f_inflate_table + 0x170)) : word)) m s6a_rom) R HR Hfr Hms.
  1: symexF_open s6a_segs itC1 20%nat [false; false; false] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat)]
        [(10, EVar 32%nat); (13, EVar 32%nat); (12, EVar 33%nat); (20, ELit 2147450880); (23, EVar 34%nat)]
        [(32%nat, 2^63); (33%nat, 2^9); (34%nat, 2^63); (35%nat, 16); (36%nat, 2^15)] NoRegions
        [S + 168 + (lo + i) * 2; codes - i; F + 32; len; c] NoVals F0 F0' RNG
        (mkst regs (((waddr! (AddrA.f_inflate_table + 0x170)) : word)) m s6a_rom) R HR Hfr Hms.
  13: obF_acc.
  12: obF_sok.
  11: obF_fb.
  10: obF_vb.
  9: obF_pins.
  8: obF_sc.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try side.
  all: try sh_rd.
  all: try symex_read_auto.
  all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CLT-LEFT" G end.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [do 2 f_equal; lia|].
  all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: symex_reg HR (10%bv : reg) as A10; symex_reg HR (13%bv : reg) as A13; symex_reg HR (12%bv : reg) as A12.
  all: split; [rewrite A10; f_equal; first [lia | brc | mlia]|].
  all: split; [rewrite A13; f_equal; first [lia | brc | mlia]|].
  all: split; [rewrite A12; f_equal; first [lia | brc | mlia]|].
  all: fr_weak Hfr.
Qed.

(** the loop: from symbol i to codes, count = itm_count_k lens lo codes at +0x1e0 *)
Lemma cl_loop : forall n i m wk tb nxt bt SV regs,
  n = Z.to_nat (codes - i) ->
  KC regs -> IM m (itm_count_k lens lo i) wk tb nxt bt SV -> SVin SV -> 0 <= i < codes ->
  getr regs 10 = zw (S + 168 + (lo + i) * 2) -> getr regs 13 = zw (S + 168 + (lo + i) * 2) -> getr regs 12 = zw (codes - i) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x170)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m' s6a_rom)
   /\ KC R /\ IM m' (itm_count_k lens lo codes) wk tb nxt bt SV
   /\ (forall r, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  induction n as [|n IH]; intros i m wk tb nxt bt SV regs En HK HM HSV Hi H10 H13 H12; [lia|].
  destruct (blk_CLT i m _ wk tb nxt bt SV regs HK HM Hi H10 H13 H12) as (R1 & m1 & Hms1 & Em1 & HK1 & A10 & A13 & A12 & Hfr1).
  pose proof (itm_count_k_bound lens lo i ltac:(lia) (arr_get lens (lo + i))) as Hcb.
  assert (Ecnt : itm_count_k lens lo (i + 1) =
                 arr_set (itm_count_k lens lo i) (arr_get lens (lo + i)) (arr_get (itm_count_k lens lo i) (arr_get lens (lo + i)) + 1)).
  { rewrite itm_count_k_step by lia. cbv zeta. rewrite wrap16_id by lia. reflexivity. }
  assert (HM1 : IM m1 (itm_count_k lens lo (i + 1)) wk tb nxt bt SV).
  { rewrite Em1, Ecnt. apply (ITM_cnt_store B); [exact HM | | lia | exact HSV].
    pose proof (Hblens (lo + i) ltac:(lia)). pose proof (Hl15 i ltac:(lia)). lia. }
  destruct (Z.eqb_spec (codes - i) 1) as [E1|E1].
  - exists R1, m1. split; [exact Hms1|]. split; [exact HK1|].
    split; [replace (itm_count_k lens lo codes) with (itm_count_k lens lo (i + 1)) by (f_equal; lia); exact HM1|].
    intros r Hr. apply Hfr1. exact Hr.
  - destruct (IH (i + 1) m1 wk tb nxt bt SV R1 ltac:(lia) HK1 HM1 HSV ltac:(lia) A10 A13 A12)
      as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(** CL0: +0x15c, codes = 0 goes straight to +0x1e0; else a0 = a3 = lens + 2 lo, a2 = codes *)
Lemma blk_CL0 : forall m regs,
  KC regs ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m s6a_rom)
              (mkst R (if codes =? 0 then ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word)
                       else ((waddr! (AddrA.f_inflate_table + 0x170)) : word)) m s6a_rom)
   /\ KC R /\ (codes <> 0 -> getr R 10 = zw (S + 168 + (lo + 0) * 2) /\ getr R 13 = zw (S + 168 + (lo + 0) * 2)
                             /\ getr R 12 = zw (codes - 0))
   /\ (forall r, reg_in r [10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m regs HK. pose proof HK as HK'. kcb_destr HK.
  destruct (Z.eqb_spec codes 0) as [E0|E0];
    [ symexF s6a_segs itC1 10%nat [true] NoReads [(25, EVar 32%nat); (22, EVar 33%nat)]
        [(32%nat, 2^9); (33%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC1 10%nat [false] NoReads [(25, EVar 32%nat); (22, EVar 33%nat)]
        [(32%nat, 2^9); (33%nat, 2^63)] NoRegions [codes; S + 168 + 2 * lo] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "CL0-LEFT" G end.
  all: exists R; split; [exact Hms|].
  all: split; [eapply KCb_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [intros Hc; first [lia |
         split; [symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; first [lia | brc | mlia]|];
         split; [symex_reg HR (13%bv : reg) as A13; rewrite A13; f_equal; first [lia | brc | mlia]|];
         symex_reg HR (12%bv : reg) as A12; rewrite A12; f_equal; first [lia | brc | mlia]]|].
  all: fr_weak Hfr.
Qed.

(** the count phase: +0x15c -> +0x1e0 with count = itm_count_k lens lo codes *)
Lemma count_phase : forall m wk tb nxt bt SV regs,
  KC regs -> IM m (itm_count_k lens lo 0) wk tb nxt bt SV -> SVin SV ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0x15c)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_table + 0x1e0)) : word) m' s6a_rom)
   /\ KC R /\ IM m' (itm_count_k lens lo codes) wk tb nxt bt SV
   /\ (forall r, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  fpi_facts FPI.
  intros m wk tb nxt bt SV regs HK HM HSV.
  destruct (blk_CL0 m regs HK) as (R1 & Hms1 & HK1 & Aregs & Hfr1).
  destruct (Z.eqb_spec codes 0) as [E0|E0]; [| destruct (Aregs E0) as (A10 & A13 & A12)].
  - exists R1, m. split; [exact Hms1|]. split; [exact HK1|].
    split; [replace (itm_count_k lens lo codes) with (itm_count_k lens lo 0) by (f_equal; lia); exact HM|].
    intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
  - destruct (cl_loop (Z.to_nat (codes - 0)) 0 m wk tb nxt bt SV R1 eq_refl HK1 HM HSV ltac:(lia) A10 A13 A12)
      as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HM2|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
