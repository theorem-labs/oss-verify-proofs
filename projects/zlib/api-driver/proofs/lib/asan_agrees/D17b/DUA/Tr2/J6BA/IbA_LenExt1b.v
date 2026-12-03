(*            (shared C5               , rules               ):                                 ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group LEN (g-residue,           ): NEEDBITS(extra) for a length code's extra bits on the dsl ASan image
   (part of the ASan twin of                's dist_arm), in the footprint form:
   - lx_have: from the loop head lx_H (+0x19c0) with have != 0 to the pull lx_P (+0x19dc);
   - lx_call: have = 0: in(s9 = in_desc, &next), ra = lx_R (+0x19d4);
   - lx_ret_ok / lx_ret_null: from lx_R: on to lx_P when in() served, else to the in() failure stub;
   - lx_pull: from lx_P one byte off next (its shadow: 0, or a partial granule the byte lies in), &extra's shadow
     checked through s6, hold += byte << bits, bits + 8, have - 1, a0 = extra (s3 = &extra); bits >= extra goes to
     IbA_LenExt1a.lx_D, else back to lx_H.
   zlib 1.4 (unit-d           , listing s1/dis, inflateBack + 0x1980 .. + 0x19f8): lx_H = + 0x1980 (`bnez s5`), lx_P
   = + 0x199c; the call takes in_desc from frame 432 and jumps through s10 (`jalr s10`, s10 = in()), ra = lx_R =
   + 0x1990, which first reloads a3 = &extra's shadow byte from frame 344, then `beqz a0` to the stub + 0x2720. The
   pull: hold in s11 (x27), &extra's shadow byte in a3 (x13), the shadow base in s9 (x25). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenExt1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations
   (w55 Ltac profile: 72 percent of InitBlk6a's run-320 sentence was that tactic generalizing every division in the
   context). The 11-15 tactics stay as the fallback of each first [..]. *)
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
(*      (           's              block, copied word for word by             's A08 kit): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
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

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small, ?szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => first [exact Hms | idtac "HMS" T; fail] end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia].

Definition lx_P : Z := (addr! (AddrA.f_inflateBack + 0x199c)).   (* the pull; 1.3.1: + 0x19dc *)
Definition lx_R : Z := (addr! (AddrA.f_inflateBack + 0x1990)).   (* in()'s return; 1.3.1: + 0x19d4 *)
Definition lxP_C : cfg := CFG [] [] [] [lx_P] [].
Definition lxI_C : cfg := CFG [] [] [ELit AddrA.f_ib_in] [AddrA.f_ib_in] [].
Definition lxN_C : cfg := CFG [] [] [] [pcb_innull] [].
Definition lxL_C : cfg := CFG [] [] [] [lx_D; lx_H] [].

Lemma lx_R_ret : ret_ok (zw lx_R).
Proof. unfold lx_R, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma lx_have : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (have : Z),
  getr R 21 = zw have -> 0 < have < 2 ^ 31 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw lx_H) M s6a_rom) (mkst R' (zw lx_P) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R have H21 Hhv. unfold lx_H, lx_P. symex_pc_lit.
  symexF_open s6a_segs lxP_C 5%nat [true] (@nil (option expr)) [(21, EVar 32%nat)] [(32%nat, 2^31)]
    NoRegions [have] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1980))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XV" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. first [exact (Hfr q) | apply Hfr; reflexivity].
Qed.

Lemma lx_call : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF CP : Z),
  getr R 9 = zw FA -> getr R 21 = zw 0 -> getr R 23 = zw (NF + 32) -> getr R 26 = zw AddrA.f_ib_in ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 <= CP < 2 ^ 63 ->
  cell s6a_segs M (FA + 432) 8 CP -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw lx_H) M s6a_rom) (mkst R' (zw AddrA.f_ib_in) M s6a_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (NF + 32) /\ getr R' 1 = zw lx_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF CP H9 H21 H23 H26 HFA HNF HC C432 Rf. unfold lx_H. symex_pc_lit.
  symexF_open s6a_segs lxI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(9, EVar 32%nat); (21, ELit 0); (23, EVar 33%nat); (26, ELit AddrA.f_ib_in)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^63)]
    NoRegions [FA; NF + 32; CP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1980))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XC" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; unfold lx_R; reflexivity| fr_done Hfr].
Qed.

(* zlib 1.4: in()'s return first reloads a3 = &extra's shadow byte from frame 344 *)
Lemma lx_ret_ok : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA n X : Z),
  getr R 10 = zw n -> 0 < n < 2 ^ 31 -> getr R 9 = zw FA -> 0 < FA < 2 ^ 59 -> 0 <= X < 2 ^ 63 ->
  cell s6a_segs M (FA + 344) 8 X -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw lx_R) M s6a_rom) (mkst R' (zw lx_P) M s6a_rom)
    /\ getr R' 21 = zw n /\ getr R' 13 = zw X /\ (forall q, reg_in q [13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA n X H10 Hn H9 HFA HX C344 Rf. unfold lx_R, lx_P. symex_pc_lit.
  symexF_open s6a_segs lxP_C 10%nat [false] [RVal (EVar 34%nat)] [(10, EVar 32%nat); (9, EVar 33%nat)]
    [(32%nat, 2^31); (33%nat, 2^59); (34%nat, 2^63)]
    NoRegions [n; FA; X] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1990))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XO" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Lemma lx_ret_null : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA X : Z),
  getr R 10 = zw 0 -> getr R 9 = zw FA -> 0 < FA < 2 ^ 59 -> 0 <= X < 2 ^ 63 ->
  cell s6a_segs M (FA + 344) 8 X -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw lx_R) M s6a_rom) (mkst R' (zw pcb_innull) M s6a_rom)
    /\ getr R' 13 = zw X /\ (forall q, reg_in q [13; 21]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA X H10 H9 HFA HX C344 Rf. unfold lx_R, pcb_innull. symex_pc_lit.
  symexF_open s6a_segs lxN_C 10%nat [true] [RVal (EVar 33%nat)] [(10, ELit 0); (9, EVar 32%nat)]
    [(32%nat, 2^59); (33%nat, 2^63)]
    NoRegions [FA; X] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1990))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XN" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity | fr_done Hfr].
Qed.

Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (NF S e hold bits have nx byte P L : Z).
  Variable RNG : footprint.
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis H25 : getr R 25 = zw SHB.
  Hypothesis H19 : getr R 19 = zw (S + 116).
  Hypothesis H13 : getr R 13 = zw ((S + 116) / 2 ^ 3 + 2147450880).
  Hypothesis H27 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H21 : getr R 21 = zw have.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis He : 1 <= e <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits < e.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= nx < P + L.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : cell s6a_segs M nx 1 byte.
  Hypothesis C100 : cell s6a_segs M (S + 116) 4 e.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rn : rng RNG (NF + 32) 8.
  Hypothesis Rp : rng RNG P L.
  Hypothesis Rpsh : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Definition lxp_mem : word -> option BvBase.byte := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (nx + 1)).

  Lemma lx_pull :
    exists R', mstepsF s6a_segs RNG (mkst R (zw lx_P) M s6a_rom)
                  (mkst R' (zw (if e <=? bits + 8 then lx_D else lx_H)) lxp_mem s6a_rom)
      /\ getr R' 27 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
      /\ getr R' 10 = zw e
      /\ (forall q, reg_in q [10; 11; 12; 18; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof using H23 H25 H19 H13 H27 H18 H21 HNF HS He Hh Hb Hhv Hby HP HL HPL Hx DPN DNS AmN AmS AmP ZS Zp Cnx Cby C100
              WN Rs Rsh Rn Rp Rpsh.
    assert (P15 : 2 ^ bits <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
    assert (B100 : 0 <= (S + 116) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range nx ltac:(lia)) as Rx. rewrite shadow_of_div in Rx. unfold SHB in H25, Rx.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS.
    unfold lx_P, lxp_mem, lx_D, lx_H.
    destruct (sh_byte s6a_segs M P L nx Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z_le_gt_dec e (bits + 8)) as [Le | Gt];
      [rewrite (proj2 (Z.leb_le e (bits + 8)) Le) | rewrite (proj2 (Z.leb_gt e (bits + 8)) ltac:(lia))]; cbv iota; symex_pc_lit;
      (destruct (Z.eq_dec k 0) as [-> | Hk0]; [| pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2)]).
    - symexF_open s6a_segs lxL_C 30%nat [false; false; false]
        [RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (19, EVar 33%nat); (13, EVar 34%nat); (27, EVar 35%nat);
         (18, EVar 36%nat); (21, EVar 37%nat)]
        [(32%nat, 2^48); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^15); (36%nat, 15); (37%nat, 2^31);
         (39%nat, 2^47); (40%nat, 256); (41%nat, 16)]
        NoRegions [NF + 32; S + 116; (S + 116) / 2 ^ 3 + 2147450880; hold; bits; have; 0; nx; byte; e] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x199c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XP0H" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (18%bv : reg)|]. split; [regv HR (21%bv : reg)|].
      split; [regv HR (10%bv : reg)|]. fr_done Hfr.
    - symexF_open s6a_segs lxL_C 30%nat [true; true; false; false]
        [RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (19, EVar 33%nat); (13, EVar 34%nat); (27, EVar 35%nat);
         (18, EVar 36%nat); (21, EVar 37%nat)]
        [(32%nat, 2^48); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^15); (36%nat, 15); (37%nat, 2^31);
         (38%nat, 8); (39%nat, 2^47); (40%nat, 256); (41%nat, 16)]
        NoRegions [NF + 32; S + 116; (S + 116) / 2 ^ 3 + 2147450880; hold; bits; have; k; nx; byte; e] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x199c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XP1H" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (18%bv : reg)|]. split; [regv HR (21%bv : reg)|].
      split; [regv HR (10%bv : reg)|]. fr_done Hfr.
    - symexF_open s6a_segs lxL_C 30%nat [false; false; true]
        [RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (19, EVar 33%nat); (13, EVar 34%nat); (27, EVar 35%nat);
         (18, EVar 36%nat); (21, EVar 37%nat)]
        [(32%nat, 2^48); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^15); (36%nat, 15); (37%nat, 2^31);
         (39%nat, 2^47); (40%nat, 256); (41%nat, 16)]
        NoRegions [NF + 32; S + 116; (S + 116) / 2 ^ 3 + 2147450880; hold; bits; have; 0; nx; byte; e] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x199c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XP0M" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (18%bv : reg)|]. split; [regv HR (21%bv : reg)|].
      split; [regv HR (10%bv : reg)|]. fr_done Hfr.
    - symexF_open s6a_segs lxL_C 30%nat [true; true; false; true]
        [RVal (EVar 39%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat)]
        [(23, EVar 32%nat); (25, ELit 2147450880); (19, EVar 33%nat); (13, EVar 34%nat); (27, EVar 35%nat);
         (18, EVar 36%nat); (21, EVar 37%nat)]
        [(32%nat, 2^48); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^15); (36%nat, 15); (37%nat, 2^31);
         (38%nat, 8); (39%nat, 2^47); (40%nat, 256); (41%nat, 16)]
        NoRegions [NF + 32; S + 116; (S + 116) / 2 ^ 3 + 2147450880; hold; bits; have; k; nx; byte; e] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x199c))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-XP1M" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (18%bv : reg)|]. split; [regv HR (21%bv : reg)|].
      split; [regv HR (10%bv : reg)|]. fr_done Hfr.
  Qed.
End Pull.
End FXG.
