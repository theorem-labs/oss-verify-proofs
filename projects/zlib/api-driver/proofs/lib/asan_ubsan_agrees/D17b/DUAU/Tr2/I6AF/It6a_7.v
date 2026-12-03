(* inflate_table, the fill set-up for CODES, LENS and DISTS: the table pointer, its shadow byte and alignment,
   the root check and the loop state; the five set-up walks run open, one obligation per sentence. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac acc_base x := lazymatch x with | ?v + _ => acc_base v | ?v - _ => acc_base v | ?v => v end.
Local Ltac acc_lit z := lazymatch z with | Zpos _ => idtac | Z0 => idtac end.

Local Ltac dlia :=
  repeat match goal with
         | |- context [?X / ?d] =>
             lazymatch d with 2 ^ _ => idtac | Zpos _ => idtac end;
             lazymatch X with context [_ / _] => fail | _ => idtac end;
             generalize (Z.div_mod X d ltac:(lia)) (Z.mod_pos_bound X d ltac:(lia));
             generalize (X mod d); generalize (X / d); intros
         end;
  lia.
Local Ltac acc_side := lazymatch goal with |- context [_ / _] => dlia | |- _ => lia end.
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        first [ match goal with
                | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                    let b := acc_base P in is_var b; lazymatch X with context [b] => idtac end;
                    eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
                      [exact H | reflexivity | acc_side | acc_side]
                end
              | match goal with
                | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                    let b := acc_base P in acc_lit b;
                    eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
                      [exact H | reflexivity | acc_side | acc_side]
                end ]
    | zw ?A =>
        first [ match goal with
                | H : rng RNG ?lo ?len |- _ =>
                    lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
                    let b := acc_base lo in is_var b; lazymatch A with context [b] => idtac end;
                    eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | acc_side | acc_side]
                end
              | match goal with
                | H : rng RNG ?lo ?len |- _ =>
                    lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
                    let b := acc_base lo in acc_lit b;
                    eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | acc_side | acc_side]
                end ]
    end
  end.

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
Local Ltac obF_acc0 :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.

Local Ltac ob_isZ T :=
  lazymatch T with
  | ?A /\ ?B => ob_isZ A; ob_isZ B
  | @eq Z _ _ => idtac | ~ (@eq Z _ _) => idtac | Z.le _ _ => idtac | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac | Z.gt _ _ => idtac | rng _ _ _ => idtac
  end.
Local Ltac ob_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif ob_isZ T then fail else clear H
         end.
Local Ltac obF_acc := first [ solve [ ob_keep; obF_acc0 ] | obF_acc0 ].

Local Ltac obA1 :=
  first [ solve [ ob_keep; cbv beta iota; symex_cbn; symexF_acc ] | (cbv beta iota; symex_cbn; try symexF_acc) ].
Local Ltac obS1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obT := lazymatch goal with |- ?G => change (@id Prop G) end.
Local Ltac obGA := lazymatch goal with |- @id Prop ?G => change G; obA1 end.
Local Ltac obGS := lazymatch goal with |- @id Prop ?G => change G; lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end end.
Local Ltac obGC := lazymatch goal with |- @id Prop ?G => change G; symex_auto end.

Lemma bytes8_eq : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 -> Z_to_le_bytes 8 a = Z_to_le_bytes 8 b.
Proof. intros a b H. rewrite <- (Z_to_le_bytes_mod64 8 a), <- (Z_to_le_bytes_mod64 8 b) by lia. rewrite H. reflexivity. Qed.

Definition svin_b (SV : list (Z * nat * Z)) : bool :=
  forallb (fun e => let '(o, w, _) := e in (8 <=? o) && (o + Z.of_nat w <=? 152)) SV.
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

Definition LBASE_A : Z := AddrAU.d_inflate_table__lbase.
Definition LEXT_A : Z := AddrAU.d_inflate_table__lext.
Definition DBASE_A : Z := AddrAU.d_inflate_table__dbase.
Definition DEXT_A : Z := AddrAU.d_inflate_table__dext.
Definition dflA (ty : codetype) : Z := match ty with DISTS => 1 | _ => 0 end.
Definition lflA (ty : codetype) : Z := match ty with LENS => 1 | _ => 0 end.

Definition tflA (ty : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.codetype) : Z := match ty with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODES => 0 | _ => 1 end.

Definition BSA (S : Z) (ty : codetype) : Z := match ty with CODES => 0 | LENS => LBASE_A | DISTS => DBASE_A end.
Definition EXA (S : Z) (ty : codetype) : Z := match ty with CODES => 0 | LENS => LEXT_A | DISTS => DEXT_A end.

Definition SV0 (S F : Z) : list (Z * nat * Z) := [(120, 8%nat, S + 160); (144, 8%nat, F)].
Definition TSV (S : Z) (ty : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.codetype) : list (Z * nat * Z) :=
  match ty with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODES => [(72, 8%nat, 20); (16, 8%nat, 0); (56, 8%nat, 0); (48, 8%nat, 0)]
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENS => [(48, 8%nat, LBASE_A); (16, 8%nat, LEXT_A); (72, 8%nat, 257); (56, 8%nat, 1)]
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DISTS => [(48, 8%nat, DBASE_A); (16, 8%nat, DEXT_A); (56, 8%nat, 1); (72, 8%nat, 0)]
  end.

Definition SVM (S F root : Z) (ty : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.codetype) (used low curr sym : Z) : list (Z * nat * Z) :=
  [(16, 8%nat, EXA S ty); (24, 8%nat, (S + 160) / 2 ^ 3 + 2147450880); (32, 8%nat, 2 ^ root - 1); (40, 8%nat, used);
   (48, 8%nat, BSA S ty); (56, 8%nat, tflA ty); (72, 8%nat, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_match ty); (80, 8%nat, 2 ^ 64 - 1 - (S + 808));
   (88, 8%nat, low); (96, 8%nat, curr); (104, 8%nat, sym); (112, 8%nat, 2 ^ 64 - 1 - (F + 32));
   (120, 8%nat, S + 160); (144, 8%nat, F)].
Definition lowv (l : Z) : Z := if l =? 4294967295 then -1 else l.

Lemma lnot_mod64_both : forall x, Z.lxor x (-1) mod 2 ^ 64 = (2 ^ 64 - 1 - x) mod 2 ^ 64.
Proof. intros x. apply zw_eq_iff. apply zw_not_both. Qed.

Lemma mod8_of_mod16_both : forall s k, s mod 16 = 0 -> (s + 8 * k) mod 2 ^ 3 = 0.
Proof.
  intros s k Hs. change (2 ^ 3) with 8.
  apply Z.mod_divide in Hs; [| lia]. destruct Hs as [q Hq]. subst s.
  replace (q * 16 + 8 * k) with ((q * 2 + k) * 8) by lia. apply Z_mod_mult.
Qed.

Definition KMb (spb s1 pb S lo F cty root max : Z) (v8 v18 v26 v3 v4 : word) (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw s1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 808) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + 2 * lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cty
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (F + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw root /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw max
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880)

  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = v8 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = v18 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = v26 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 = v3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = v4.
Definition kmb_list : list reg := [2; 9; 19; 20; 21; 22; 23; 24; 27; 14; 15; 13; 8; 18; 26; 3; 4]%bv.
Definition kmb_kept (L : list reg) : bool := forallb (fun k => negb (reg_in k L)) kmb_list.

Lemma KMb_frame : forall spb s1 pb S lo F cty root max v8 v18 v26 v3 v4 regs R L,
  kmb_kept L = true -> KMb spb s1 pb S lo F cty root max v8 v18 v26 v3 v4 regs ->
  (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r L = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r) -> KMb spb s1 pb S lo F cty root max v8 v18 v26 v3 v4 R.
Proof.
  intros spb s1 pb S lo F cty root max v8 v18 v26 v3 v4 regs R L HL HK Hfr.
  unfold kmb_kept, kmb_list in HL. cbn [forallb] in HL.
  repeat match type of HL with
  | (negb ?b && _) = true => let H := fresh "Hk" in apply andb_prop in HL as [H HL]; apply Bool.negb_true_iff in H
  | negb ?b = true => apply Bool.negb_true_iff in HL
  end.
  unfold KMb in *.
  repeat match goal with |- _ /\ _ => split end;
  match goal with |- getr R ?k = _ => rewrite (Hfr k) by assumption end; tauto.
Qed.

Definition MSR (S : Z) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.ItSt) (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 808 + 2 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_sym st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st).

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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition itC7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
  [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x684)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xcc0))] [].
Definition itC7f : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
  [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x74c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xcc0))] [].

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation KC2 := (KCb spb s1 pb S lo (codes * 4294967296) F cty).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.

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
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].

Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.

Lemma ITM_slot_frame : forall CB m cnt wk tb nxt bt SV o v SV',
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> 8 <= o -> o + 8 <= 120 ->
  fcells s6a_segs s1 (wbytes m (zw (s1 + o)) (Z_to_le_bytes 8 v)) SV' ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw (s1 + o)) (Z_to_le_bytes 8 v)) cnt wk tb nxt bt SV'.
Proof using HF HS HdFs HdSF HdSs Hpb Hs1.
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

Lemma ITM_slot_add : forall CB m cnt wk tb nxt bt SV o v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> a = s1 + o -> bs = Z_to_le_bytes 8 v ->
  svin_b SV = true -> sv_miss SV o = true -> 8 <= o -> o + 8 <= 120 ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb nxt bt ((o, 8%nat, v) :: SV).
Proof using HF HS HdFs HdSF HdSs Hpb Hs1.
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

Lemma ITM_slot_rep : forall CB m cnt wk tb nxt bt SV o v a bs,
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> a = s1 + o -> bs = Z_to_le_bytes 8 v ->
  svin_b SV = true -> sv_okrep SV o = true -> 8 <= o -> o + 8 <= 120 ->
  ITMEM M0 S pb F s1 CB (wbytes m (zw a) bs) cnt wk tb nxt bt (svrep SV o v).
Proof using HF HS HdFs HdSF HdSs Hpb Hs1.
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

Lemma ITM_incl : forall CB m cnt wk tb nxt bt SV SV',
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> incl SV' SV -> ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV'.
Proof using.
  intros CB m cnt wk tb nxt bt SV SV' H Hi.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  unfold ITMEM. repeat (split; [assumption|]).
  unfold fcells in *. rewrite Forall_forall in Fs |- *. intros e He. apply Fs. apply Hi. exact He.
Qed.
Lemma ITM_cb : forall CB CB' m cnt wk tb nxt bt SV, CB <= CB' ->
  ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> ITMEM M0 S pb F s1 CB' m cnt wk tb nxt bt SV.
Proof using HF HS HdFs HdSF HdSs Hs1.
  intros CB CB' m cnt wk tb nxt bt SV Hle H.
  destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  unfold ITMEM. repeat (split; [assumption|]). split; [intros i Hi; specialize (Bc i Hi); lia|].
  repeat (split; [assumption|]). exact Fs.
Qed.

Lemma ITM_slot_skip : forall CB m cnt wk tb nxt bt SV o v a bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.ITMEM M0 S pb F s1 CB m cnt wk tb nxt bt SV -> a = s1 + o -> bs = Z_to_le_bytes 8 v ->
  svin_b SV = true -> sv_miss SV o = true -> 8 <= o -> o + 8 <= 120 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.ItMemA.ITMEM M0 S pb F s1 CB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) cnt wk tb nxt bt SV.
Proof using HF HS HdFs HdSF HdSs Hpb Hs1.
  intros CB m cnt wk tb nxt bt SV o v a bs H Ea Eb HSV Hm Ho1 Ho2.
  eapply ITM_incl; [exact (ITM_slot_add CB m cnt wk tb nxt bt SV o v a bs H Ea Eb HSV Hm Ho1 Ho2)|].
  intros e He. right. exact He.
Qed.

Local Ltac bval :=
  apply bytes8_eq; rewrite ?zaluw_sll_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  first [reflexivity | apply lnot_mod64_both | f_equal; lia | mlia].

Local Ltac slot_adds HM :=
  lazymatch goal with
  | |- ITMEM _ _ _ _ _ _ (wbytes _ _ _) _ _ _ _ _ (_ :: _) =>
      eapply ITM_slot_add; [ slot_adds HM | lia | bval | reflexivity | reflexivity | lia | lia ]
  | |- _ => exact HM
  end.
Local Ltac slot_add1 := eapply ITM_slot_add; [ | lia | bval | reflexivity | reflexivity | lia | lia ].

Lemma blk_TS : forall ty m cnt wk tb nxt bt regs,
  cty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty -> KC2 regs -> IM m cnt wk tb nxt bt (SV0 S F) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x5f8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x684)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC2 R /\ IM m' cnt wk tb nxt bt (TSV S ty ++ SV0 S F)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hpb Hs1.
  fpi_facts FPI.
  intros ty m cnt wk tb nxt bt regs Hty HK HM.
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  pose proof HK as HK'. kcb_destr HK.
  destruct ty; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6] in Hty; subst cty; cbn [TSV SV0 app].
  - symexF s6a_segs itC7 30%nat [false; false; false] NoReads
      [(23, ELit 0); (9, EVar 32%nat)] [(32%nat, 2^63)] NoRegions [s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x5f8)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try sh_sep. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-C" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [slot_add1; slot_add1; slot_add1; slot_add1;
            eapply (ITM_slot_skip _ _ _ _ _ _ _ _ 56 1); [exact HM | lia | bval | reflexivity | reflexivity | lia | lia]|].
    fr_weak Hfr.
  - symexF s6a_segs itC7 30%nat [false; true] NoReads
      [(23, ELit 1); (9, EVar 32%nat)] [(32%nat, 2^63)] NoRegions [s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x5f8)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try sh_sep. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-L" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [unfold LBASE_A, LEXT_A; slot_adds HM|].
    fr_weak Hfr.
  - symexF s6a_segs itC7 30%nat [true] NoReads
      [(23, ELit 2); (9, EVar 32%nat)] [(32%nat, 2^63)] NoRegions [s1] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x5f8)) : word) m s6a_rom) R HR Hfr Hms.
    all: try side. all: try sh_sep. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "TS-LEFT-D" G end.
    exists R; eexists; split; [exact Hms|].
    split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|].
    split; [unfold DBASE_A, DEXT_A; slot_adds HM|].
    fr_weak Hfr.
Qed.

Local Ltac fs_run ty dirs root mn nx m regs R HR Hfr Hms :=
  symexF s6a_segs itC7f 60%nat dirs [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat)]
    [(9, EVar 32%nat); (20, ELit 2147450880); (14, EVar 33%nat); (23, ELit ty); (21, EVar 36%nat); (24, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
    [s1; root; S + 160; S + 1384 + 4 * nx; S + 808; F + 32]
    NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x684)) : word) m s6a_rom) R HR Hfr Hms.
Local Ltac fs_open ty dirs root mn nx m regs R HR Hfr Hms :=
  symexF_open s6a_segs itC7f 60%nat dirs [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat)]
    [(9, EVar 32%nat); (20, ELit 2147450880); (14, EVar 33%nat); (23, ELit ty); (21, EVar 36%nat); (24, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 16); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^63); (37%nat, 2^63)] NoRegions
    [s1; root; S + 160; S + 1384 + 4 * nx; S + 808; F + 32]
    NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAU.f_inflate_table + 0x684)) : word) m s6a_rom) R HR Hfr Hms.

Local Ltac tb_al H16 :=
  lazymatch goal with
  | |- _ mod _ = 0 => replace (S + 160) with (S + 8 * 20) by lia; apply (mod8_of_mod16_both _ _ H16)
  end.

Local Ltac fs_sw HS16 := try side; try sh_rd; try sh_sep; try cell_rd; try tb_al HS16; guards.
Lemma blk_FS : forall ty root mx mn nx m cnt wk tb bt regs,
  cty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty -> KC2 regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw root -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mn ->
  1 <= root <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880) ->
  IM m cnt wk tb (S + 1384 + 4 * nx) bt (TSV S ty ++ SV0 S F) -> 0 <= nx < 1444 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x684)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_not_enough ty (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_used root) then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xcc0)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x74c)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_not_enough ty (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_used root) = true ->
         KC2 R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1 /\ IM m' cnt wk tb (S + 1384 + 4 * nx) bt (SV0 S F))
   /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_not_enough ty (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_used root) = false ->
         KMb spb s1 pb S lo F cty root mx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4) R
         /\ MSR S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_st0 mn nx root cnt tb wk) R
         /\ IM m' cnt wk tb (S + 1384 + 4 * nx) bt (SVM S F root ty (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_used root) (lowv 4294967295) root 0))
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 5; 6; 10; 11; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FPI HF HS HdFs HdSF HdSs Hpb Hs1.
  fpi_facts FPI.
  intros ty root mx mn nx m cnt wk tb bt regs Hty HK H14 H15 H12 Hr H13 HM Hnx.
  destruct (ITM_map B _ _ _ _ _ _ _ HM) as (MS & MF & Ms). unfold mapped in MS, MF, Ms.
  destruct (ITM_sh B _ _ _ _ _ _ _ HM) as (ShS & _ & _).
  pose proof (ib_amS _ _ _ _ _ _ _ _ B) as AmS. pose proof (ib_ams _ _ _ _ _ _ _ _ B) as Ams.
  pose proof HM as HM'. destruct HM' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cn & _ & Fs).
  assert (C120 : cell s6a_segs m (s1 + 120) 8 (S + 160)).
  { apply (fcells_get s6a_segs s1 m _ 120 8 (S + 160) Fs). apply in_or_app. right. cbn [SV0 In]. left. reflexivity. }
  assert (P2 : 1 <= 2 ^ root <= 32768).
  { split; [change 1 with (2 ^ 0) | change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia. }
  pose proof HS as (HS0 & HS1 & HS16).
  rewrite (ne_root ty root Hr). pose proof HK as HK'. kcb_destr HK.
  change (lowv 4294967295) with (-1). rewrite itm_used_pow2 by lia.

  assert (Post1 : forall (R : bvmap 5 word) m',
            (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r) ->
            getr R 10 = zw 1 -> IM m' cnt wk tb (S + 1384 + 4 * nx) bt (SV0 S F) ->
            KC2 R /\ getr R 10 = zw 1 /\ IM m' cnt wk tb (S + 1384 + 4 * nx) bt (SV0 S F)).
  { intros R m' Hfr A10 HM1. split; [eapply KCb_frame; [| exact HK' | exact Hfr]; reflexivity|]. split; assumption. }
  destruct ty; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6] in Hty; subst cty; cbv beta iota.
  -
    fs_open 0 [false; false; false; false; true; true; false] root mn nx m regs R HR Hfr Hms.
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
    19: obGA.
    18: obGA.
    17: obGA.
    16: obGA.
    15: obGA.
    14: obGA.
    13: obGA.
    12: obGA.
    11: obGA.
    10: obGA.
    9: obGA.
    8: obGA.
    7: obGA.
    6: obGA.
    5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
    15: obGS.
    14: obGS.
    13: obGS.
    12: obGS.
    11: obGS.
    10: obGS.
    9: obGS.
    8: obGS.
    7: obGS.
    6: obGS.
    5: obGS.
    4: obF_fb.
    3: obF_vb.
    2: obF_pins.
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
    12: obGC.
    11: obGC.
    10: obGC.
    9: obGC.
    8: obGC.
    7: obGC.
    6: obGC.
    5: obGC.
    4: obGC.
    3: obGC.
    2: obGC.
    1: obGC.
    5: fs_sw HS16.
    4: fs_sw HS16.
    3: fs_sw HS16.
    2: fs_sw HS16.
    1: fs_sw HS16.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FS-LEFT-C" G end.
    exists R; eexists; split; [exact Hms|].
    split; [intros Hc; discriminate|].
    split; [intros _|fr_weak Hfr].
    split.
    { unfold KMb. repeat split; match goal with |- getr R ?k = _ => rewrite (Hfr k) by reflexivity end; first [assumption | reflexivity]. }
    split.
    { unfold MSR, itm_st0. cbn [t_sym t_drop t_huff t_len t_next].
      split; [rg HR (10%bv : reg)|]. split; [rewrite (Hfr 12%bv) by reflexivity; rewrite H12; f_equal; lia|].
      split; [symex_reg HR (6%bv : reg) as A6; rewrite A6; first [rewrite H12; reflexivity | rewrite H12, u_zw, zw_mod; reflexivity | match goal with |- ?G => idtac "FS-t1" G end]|].
      split; [rg HR (5%bv : reg)|]. split; [rg HR (29%bv : reg) | rg HR (1%bv : reg)]. }
    eapply (ITM_incl _ _ _ _ _ _ _
              ((96, 8%nat, root) :: (88, 8%nat, -1) :: (32, 8%nat, 2 ^ root - 1) :: (40, 8%nat, 2 ^ root)
                 :: (80, 8%nat, 2 ^ 64 - 1 - (S + 808)) :: (112, 8%nat, 2 ^ 64 - 1 - (F + 32)) :: (104, 8%nat, 0)
                 :: (24, 8%nat, (S + 160) / 2 ^ 3 + 2147450880) :: (TSV S CODES ++ SV0 S F))).
    { cbn [TSV SV0 app] in HM |- *; slot_adds HM. }
    unfold SVM. intros e He. cbn [In] in He.
    repeat match type of He with
           | _ \/ _ => destruct He as [He|He];
                       [ subst e; cbn [TSV SV0 app In tflA BSA EXA it_match]; repeat (first [left; reflexivity | right]) |]
           | False => contradiction
           end.
  -
    destruct (Z.ltb_spec 9 root) as [Hg|Hg].
    + fs_open 1 [false; false; false; false; false; true] root mn nx m regs R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
      11: obGC.
      10: obGC.
      9: obGC.
      8: obGC.
      7: obGC.
      6: obGC.
      5: obGC.
      4: obGC.
      3: obGC.
      2: obGC.
      1: obGC.
      5: fs_sw HS16.
      4: fs_sw HS16.
      3: fs_sw HS16.
      2: fs_sw HS16.
      1: fs_sw HS16.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FS-LEFT-L1" G end.
      exists R; eexists; split; [exact Hms|].
      split; [intros _; apply Post1; [fr_weak Hfr | rg HR (10%bv : reg) |
               eapply (ITM_slot_skip _ _ _ _ _ _ _ _ 24 _);
                 [eapply ITM_incl; [exact HM | intros e He; apply in_or_app; right; exact He]
                 | lia | bval | reflexivity | reflexivity | lia | lia]]|].
      split; [intros Hc; discriminate|]. fr_weak Hfr.
    + fs_open 1 [false; false; false; false; false; false; true; false] root mn nx m regs R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      19: obGA.
      18: obGA.
      17: obGA.
      16: obGA.
      15: obGA.
      14: obGA.
      13: obGA.
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      15: obGS.
      14: obGS.
      13: obGS.
      12: obGS.
      11: obGS.
      10: obGS.
      9: obGS.
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
      13: obGC.
      12: obGC.
      11: obGC.
      10: obGC.
      9: obGC.
      8: obGC.
      7: obGC.
      6: obGC.
      5: obGC.
      4: obGC.
      3: obGC.
      2: obGC.
      1: obGC.
      5: fs_sw HS16.
      4: fs_sw HS16.
      3: fs_sw HS16.
      2: fs_sw HS16.
      1: fs_sw HS16.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FS-LEFT-L0" G end.
      exists R; eexists; split; [exact Hms|].
      split; [intros Hc; discriminate|].
      split; [intros _|fr_weak Hfr].
      split.
      { unfold KMb. repeat split; match goal with |- getr R ?k = _ => rewrite (Hfr k) by reflexivity end; first [assumption | reflexivity]. }
      split.
      { unfold MSR, itm_st0. cbn [t_sym t_drop t_huff t_len t_next].
        split; [rg HR (10%bv : reg)|]. split; [rewrite (Hfr 12%bv) by reflexivity; rewrite H12; f_equal; lia|].
        split; [symex_reg HR (6%bv : reg) as A6; rewrite A6; first [rewrite H12; reflexivity | rewrite H12, u_zw, zw_mod; reflexivity | match goal with |- ?G => idtac "FS-t1" G end]|].
        split; [rg HR (5%bv : reg)|]. split; [rg HR (29%bv : reg) | rg HR (1%bv : reg)]. }
      eapply (ITM_incl _ _ _ _ _ _ _
                ((96, 8%nat, root) :: (88, 8%nat, -1) :: (32, 8%nat, 2 ^ root - 1) :: (40, 8%nat, 2 ^ root)
                   :: (80, 8%nat, 2 ^ 64 - 1 - (S + 808)) :: (112, 8%nat, 2 ^ 64 - 1 - (F + 32)) :: (104, 8%nat, 0)
                   :: (24, 8%nat, (S + 160) / 2 ^ 3 + 2147450880) :: (TSV S LENS ++ SV0 S F))).
      { cbn [TSV SV0 app] in HM |- *; slot_adds HM. }
      unfold SVM. intros e He. cbn [In] in He.
      repeat match type of He with
             | _ \/ _ => destruct He as [He|He];
                         [ subst e; cbn [TSV SV0 app In tflA BSA EXA it_match]; repeat (first [left; reflexivity | right]) |]
             | False => contradiction
             end.
  -
    destruct (Z.ltb_spec 9 root) as [Hg|Hg].
    + fs_open 2 [false; false; false; false; true; false; true] root mn nx m regs R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
      12: obGC.
      11: obGC.
      10: obGC.
      9: obGC.
      8: obGC.
      7: obGC.
      6: obGC.
      5: obGC.
      4: obGC.
      3: obGC.
      2: obGC.
      1: obGC.
      5: fs_sw HS16.
      4: fs_sw HS16.
      3: fs_sw HS16.
      2: fs_sw HS16.
      1: fs_sw HS16.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FS-LEFT-D1" G end.
      exists R; eexists; split; [exact Hms|].
      split; [intros _; apply Post1; [fr_weak Hfr | rg HR (10%bv : reg) |
               eapply (ITM_slot_skip _ _ _ _ _ _ _ _ 24 _);
                 [eapply ITM_incl; [exact HM | intros e He; apply in_or_app; right; exact He]
                 | lia | bval | reflexivity | reflexivity | lia | lia]]|].
      split; [intros Hc; discriminate|]. fr_weak Hfr.
    + fs_open 2 [false; false; false; false; true; false; false; false] root mn nx m regs R HR Hfr Hms.
      6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; obT).
      19: obGA.
      18: obGA.
      17: obGA.
      16: obGA.
      15: obGA.
      14: obGA.
      13: obGA.
      12: obGA.
      11: obGA.
      10: obGA.
      9: obGA.
      8: obGA.
      7: obGA.
      6: obGA.
      5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; obT).
      15: obGS.
      14: obGS.
      13: obGS.
      12: obGS.
      11: obGS.
      10: obGS.
      9: obGS.
      8: obGS.
      7: obGS.
      6: obGS.
      5: obGS.
      4: obF_fb.
      3: obF_vb.
      2: obF_pins.
      1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; obT).
      13: obGC.
      12: obGC.
      11: obGC.
      10: obGC.
      9: obGC.
      8: obGC.
      7: obGC.
      6: obGC.
      5: obGC.
      4: obGC.
      3: obGC.
      2: obGC.
      1: obGC.
      5: fs_sw HS16.
      4: fs_sw HS16.
      3: fs_sw HS16.
      2: fs_sw HS16.
      1: fs_sw HS16.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "FS-LEFT-D0" G end.
      exists R; eexists; split; [exact Hms|].
      split; [intros Hc; discriminate|].
      split; [intros _|fr_weak Hfr].
      split.
      { unfold KMb. repeat split; match goal with |- getr R ?k = _ => rewrite (Hfr k) by reflexivity end; first [assumption | reflexivity]. }
      split.
      { unfold MSR, itm_st0. cbn [t_sym t_drop t_huff t_len t_next].
        split; [rg HR (10%bv : reg)|]. split; [rewrite (Hfr 12%bv) by reflexivity; rewrite H12; f_equal; lia|].
        split; [symex_reg HR (6%bv : reg) as A6; rewrite A6; first [rewrite H12; reflexivity | rewrite H12, u_zw, zw_mod; reflexivity | match goal with |- ?G => idtac "FS-t1" G end]|].
        split; [rg HR (5%bv : reg)|]. split; [rg HR (29%bv : reg) | rg HR (1%bv : reg)]. }
      eapply (ITM_incl _ _ _ _ _ _ _
                ((96, 8%nat, root) :: (88, 8%nat, -1) :: (32, 8%nat, 2 ^ root - 1) :: (40, 8%nat, 2 ^ root)
                   :: (80, 8%nat, 2 ^ 64 - 1 - (S + 808)) :: (112, 8%nat, 2 ^ 64 - 1 - (F + 32)) :: (104, 8%nat, 0)
                   :: (24, 8%nat, (S + 160) / 2 ^ 3 + 2147450880) :: (TSV S DISTS ++ SV0 S F))).
      { cbn [TSV SV0 app] in HM |- *; slot_adds HM. }
      unfold SVM. intros e He. cbn [In] in He.
      repeat match type of He with
             | _ \/ _ => destruct He as [He|He];
                         [ subst e; cbn [TSV SV0 app In tflA BSA EXA it_match]; repeat (first [left; reflexivity | right]) |]
             | False => contradiction
             end.
Qed.
End Walk.
End FXG.
