(* ZIB_A, arm group LEN (g-residue,           ): the distance symbol at here on the dsl ASan image, in the footprint form,
   from here (dist_B; a0 = the entry, here.bits in a register): here.val (a4) and here.op (a3) read behind their shadow
   checks;
   - ds_term: op > 15 (not a link): a2 = here.bits, left reloaded (frame 392), hold >>= here.bits, a1 = op & 64,
     bits -= here.bits, to ds_E (the invalid-code test);
   - ds_link: op <= 15: &distcode's shadow checked, the mask of here.bits + here.op, distcode, the second-level entry
     at ((hold & mask) >> here.bits) + here.val (IbA_LenSym2p.ls_idx2) and its bits byte; here.bits + here2.bits <= bits
     goes to the second level's hit dist_B2, else a copy of bits and its loop head dist_H2.
   zlib 1.4 (G, subagent of           ,           ; read off                                 , paths by
                         from b07a4: FFT to b0958; FFFFFT / FFFFFF to b0908 / b0840): dist_B = + 0x1c84 (IbA_DistSym1a),
   ds_E = + 0x1e38, dist_B2 = + 0x1de8, dist_H2 = + 0x1d20; 21 / 38 / 39 steps, 7 / 11 / 11 loads. here.bits arrives
   in s8; here first reloads s10 = in() (frame 400) and s6 = strm (frame 264), the registers the first-level loop
   used as temporaries; the shadow base is s9. ds_term: s3 = left (frame 392); no in_desc load at 1.4. ds_link: the
   shadow of &distcode through s3, the mask in s10, `mv s6,s4` saves the entry's s4 (given as S4) and on a miss
   `mv s4,s2` makes s4 the bits copy. The fourth branch of the link (`bnez a1`, the shadow byte) is not taken. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_LenFast2a IbA_DistSym1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
Local Ltac sums_small :=
  repeat match goal with |- context [(?a + ?b) mod 2 ^ 64] => rewrite (Z.mod_small (a + b) (2 ^ 64)) by lia end.
Local Ltac idx2 := sums_small; rewrite ?ls_idx2_probe by lia; unfold ls_idx2 in *; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx2;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | rewrite ls_mask_reg by lia; reflexivity | idx2; f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition ds_E : Z := (addr! (AddrA.f_inflateBack + 0x1e38)).    (* the invalid-code test *)
Definition dist_B2 : Z := (addr! (AddrA.f_inflateBack + 0x1de8)). (* the second level's hit *)
Definition dist_H2 : Z := (addr! (AddrA.f_inflateBack + 0x1d20)). (* the second level's loop head *)
Definition dsT_C : cfg := CFG [] [] [] [ds_E] [].
Definition dsL_C : cfg := CFG [] [] [] [dist_B2; dist_H2] [].

Section AtB.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S D n i hold bits ZP S4 left : Z) (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H10 : getr R 10 = zw (D + 4 * i).
  Hypothesis H19 : getr R 24 = zw (code_bits (tab i)).
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H20 : getr R 20 = zw S4.
  Hypothesis H22 : getr R 19 = zw ((S + 128) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HD : 0 < D.
  Hypothesis HDn : D + 4 * n <= 2 ^ 47.
  Hypothesis Hi : 0 <= i < n.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : code_bits (tab i) <= bits < 64.
  Hypothesis HZP : 0 <= ZP < 2 ^ 63.
  Hypothesis HS4 : 0 <= S4 < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmD : LayoutA.amem_rng D (4 * n).
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZD : shz0 s6a_segs M D (4 * n).
  Hypothesis TAB : cells s6a_segs M D 4 4 n tab.
  Hypothesis C264 : cell s6a_segs M (FA + 264) 8 ZP.
  Hypothesis C400f : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in.
  Hypothesis C400 : cell s6a_segs M (FA + 392) 8 left.
  Hypothesis C168 : cell s6a_segs M (FA + 168) 8 (S + 128).
  Hypothesis C112S : cell s6a_segs M (S + 128) 8 D.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RD : rng RNG D (4 * n).
  Hypothesis RDsh : rng RNG (D / 2 ^ 3 + 2147450880) ((D + 4 * n - 1) / 2 ^ 3 - D / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (code_bits_range (tab i)); pose proof (code_val_range (tab i)); pose proof (code_op_range (tab i));
    unfold SHB in H24; unfold dist_B; symex_pc_lit.

  (** op > 15: drop here.bits, to the invalid-code test *)
  Lemma ds_term : 16 <= code_op (tab i) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_B) M s6a_rom) (mkst R' (zw ds_E) M s6a_rom)
      /\ getr R' 27 = zw (hold / 2 ^ code_bits (tab i)) /\ getr R' 18 = zw (bits - code_bits (tab i))
      /\ getr R' 14 = zw (code_val (tab i)) /\ getr R' 13 = zw (code_op (tab i))
      /\ getr R' 11 = zw (Z.land (code_op (tab i)) 64) /\ getr R' 26 = zw AddrA.f_ib_in /\ getr R' 22 = zw ZP
      /\ getr R' 19 = zw left
      /\ (forall q, reg_in q [10; 11; 12; 13; 14; 18; 19; 22; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H10 H19 H26 H18 H24 H22 H20 HFA HS HD HDn Hi Hh Hb HZP HS4 Hl AmS AmD ZS ZD TAB C264 C400f C400 C168 C112S
              Rf Rs Rsh RD RDsh.
    intros Hop. pre. unfold ds_E.
    symexF_open s6a_segs dsT_C 30%nat [false; false; true]
      [RVal (ELit AddrA.f_ib_in); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat);
       RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (24, EVar 34%nat); (27, EVar 35%nat); (18, EVar 36%nat);
       (25, ELit 2147450880); (19, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 64); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^60); (38%nat, 2^63);
       (39%nat, 65536); (40%nat, 256); (41%nat, 2^31)]
      NoRegions [FA; D + 4 * i; code_bits (tab i); hold; bits; (S + 128) / 2 ^ 3 + 2147450880; ZP; code_val (tab i);
                 code_op (tab i); left]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1c84))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (ls_side TAB).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DTM" G end.
    exists R'. split; [hms Hms|].
    split; [symex_reg HR (27%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
    split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [regv HR (14%bv : reg)|]. split; [regv HR (13%bv : reg)|]. split; [regv HR (11%bv : reg)|].
    split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; reflexivity|]. split; [regv HR (22%bv : reg)|].
    split; [regv HR (19%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** op <= 15 (a link): the second-level entry *)
  Lemma ds_link : forall hit : bool,
    1 <= code_op (tab i) <= 15 -> code_bits (tab i) + code_op (tab i) <= 15 -> ls_idx2 (tab i) hold < n ->
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold)) <= bits
     else bits < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) hold))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_B) M s6a_rom)
                  (mkst R' (zw (if hit then dist_B2 else dist_H2)) M s6a_rom)
      /\ getr R' 10 = zw (D + 4 * ls_idx2 (tab i) hold) /\ getr R' 12 = zw (code_bits (tab (ls_idx2 (tab i) hold)))
      /\ getr R' 26 = zw (Z.ones (code_bits (tab i) + code_op (tab i))) /\ getr R' 14 = zw (code_val (tab i))
      /\ getr R' 22 = zw S4
      /\ (hit = false -> getr R' 20 = zw bits) /\ (hit = true -> getr R' 20 = zw S4)
      /\ (forall q, reg_in q [10; 11; 12; 13; 14; 20; 22; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H10 H19 H26 H18 H24 H22 H20 HFA HS HD HDn Hi Hh Hb HZP HS4 Hl AmS AmD ZS ZD TAB C264 C400f C400 C168 C112S
              Rf Rs Rsh RD RDsh.
    intros hit Hop Hbo Hix Ht. pre. unfold dist_B2, dist_H2.
    pose proof (ls_idx2_nonneg (tab i) hold) as I0.
    pose proof (code_bits_range (tab (ls_idx2 (tab i) hold))) as Rb2.
    destruct hit.
    2: symexF_open s6a_segs dsL_C 40%nat [false; false; false; false; false; false]
          [RVal (ELit AddrA.f_ib_in); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat);
           RVal (EVar 40%nat); RVal (ELit 0);
           RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
          [(9, EVar 32%nat); (10, EVar 33%nat); (24, EVar 34%nat); (27, EVar 35%nat); (18, EVar 36%nat);
           (25, ELit 2147450880); (19, EVar 37%nat); (20, EVar 44%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^60); (38%nat, 2^63);
           (39%nat, 65536); (40%nat, 16); (41%nat, 2^60); (42%nat, 2^48); (43%nat, 256); (44%nat, 2^64)]
          NoRegions [FA; D + 4 * i; code_bits (tab i); hold; bits; (S + 128) / 2 ^ 3 + 2147450880; ZP;
                     code_val (tab i); code_op (tab i); S + 128; D; code_bits (tab (ls_idx2 (tab i) hold)); S4]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1c84))) M s6a_rom) R' HR Hfr Hms.
    7: sfo_acc. 6: sfo_sok. 5: sfo_fb. 4: sfo_vb. 3: sfo_pins. 2: sfo_sc.
    1: symexF_open s6a_segs dsL_C 40%nat [false; false; false; false; false; true]
          [RVal (ELit AddrA.f_ib_in); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat);
           RVal (EVar 40%nat); RVal (ELit 0);
           RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat)]
          [(9, EVar 32%nat); (10, EVar 33%nat); (24, EVar 34%nat); (27, EVar 35%nat); (18, EVar 36%nat);
           (25, ELit 2147450880); (19, EVar 37%nat); (20, EVar 44%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 16); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^60); (38%nat, 2^63);
           (39%nat, 65536); (40%nat, 16); (41%nat, 2^60); (42%nat, 2^48); (43%nat, 256); (44%nat, 2^64)]
          NoRegions [FA; D + 4 * i; code_bits (tab i); hold; bits; (S + 128) / 2 ^ 3 + 2147450880; ZP;
                     code_val (tab i); code_op (tab i); S + 128; D; code_bits (tab (ls_idx2 (tab i) hold)); S4]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1c84))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try idx2.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (ls_side TAB).
    all: try (idx2; symexF_acc).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-DLK" G end.
    all: exists R'; split; [hms Hms|];
         (split; [regv HR (10%bv : reg)|]); (split; [regv HR (12%bv : reg)|]); (split; [regv HR (26%bv : reg)|]);
         (split; [regv HR (14%bv : reg)|]); (split; [regv HR (22%bv : reg)|]).
    - split; [intros E; discriminate E|]. split; [intros _; regv HR (20%bv : reg) | fr_done Hfr].
    - split; [intros _; regv HR (20%bv : reg)|]. split; [intros E; discriminate E | fr_done Hfr].
  Qed.
End AtB.
End FXG.
