(*            (shared C5               , rules               ):                                 ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, arm group LEN (g-residue,           ): LEN's slow path on the dsl ASan image, one trip of the second level's
   loop with input left (the ASan twin of                  's ls_pull2_hit / ls_pull2_miss), in the footprint form:
   from ls_P2 (+0x1870) one byte off next (next + 1 stored, the byte's shadow checked: 0, or a partial granule the
   byte lies in), &lencode's shadow checked through s3, hold += byte << s11, lencode reloaded, the second-level entry
   at ((hold & s4) >> s6) + s9 and its bits byte (shadow-checked), have - 1, s11 / bits + 8; the test: s11 >= s6 +
   here2.bits goes to ls_B2 (+0x1914), else back to ls_H2 (+0x1854). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenSym1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenSym2b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenSym2d.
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
(*           (A08 helper, proof only): sfo_X = sfo_X_e; sfo_X_r word for word, split after the conjunct / Forall split so
   each produced goal can take its own sentence (the closer sentences of 1b / 2e were 2-4 s u at c5a4). *)
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac sfo_sc_r := symex_cbn; symex_auto.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_vb_r := symex_auto.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_r :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac sfo_acc_r := try symexF_acc.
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
Local Ltac idx2 :=
  sums_small; rewrite ?ls_idx2_pull by lia;
  try match goal with H : zalu ALU_SLL _ _ = _ |- _ => rewrite !H end;
  try match goal with H : ?a + ?b = ?b + ?a |- _ => rewrite !H end;
  unfold ls_idx2 in *; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx2;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | idx2; f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Section Pull2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF S A n i hold bits have nx byte P L : Z)
            (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  (* zlib 1.4 (unit-d           ): the shadow base s9, hold s11, bits s2 and its copy s4, have s5, the mask s6,
     last.bits s8, last.val s10 (1.3.1: s8 / s10 / s2 / s11 / s5 / s4 / s6 / s9) *)
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H19 : getr R 19 = zw ((S + 120) / 2 ^ 3 + 2147450880).
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H27 : getr R 20 = zw bits.
  Hypothesis H21 : getr R 21 = zw have.
  Hypothesis H20 : getr R 22 = zw (Z.ones (code_bits (tab i) + code_op (tab i))).
  Hypothesis H22 : getr R 24 = zw (code_bits (tab i)).
  Hypothesis H25 : getr R 26 = zw (code_val (tab i)).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HA : 0 < A.
  Hypothesis HAn : A + 4 * n <= 2 ^ 47.
  Hypothesis Hop : 1 <= code_op (tab i) <= 15.
  Hypothesis Hbo : code_bits (tab i) + code_op (tab i) <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 40.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Hix : ls_idx2 (tab i) (hold + byte * 2 ^ bits) < n.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= nx < P + L.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DNA : NF + 40 <= A \/ A + 4 * n <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 472 <= NF + 32.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmA : LayoutA.amem_rng A (4 * n).
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZA : shz0 s6a_segs M A (4 * n).
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : cell s6a_segs M nx 1 byte.
  Hypothesis C424 : cell s6a_segs M (FA + 424) 8 (S + 120).
  Hypothesis C104 : cell s6a_segs M (S + 120) 8 A.
  Hypothesis TAB : cells s6a_segs M A 4 4 n tab.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RA : rng RNG A (4 * n).
  Hypothesis RAsh : rng RNG (A / 2 ^ 3 + 2147450880) ((A + 4 * n - 1) / 2 ^ 3 - A / 2 ^ 3 + 1).
  Hypothesis Rn : rng RNG (NF + 32) 8.
  Hypothesis Rp : rng RNG P L.
  Hypothesis Rpsh : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (code_bits_range (tab i)); pose proof (code_val_range (tab i)); pose proof (code_op_range (tab i));
    pose proof (ls_idx2_nonneg (tab i) (hold + byte * 2 ^ bits)) as I0;
    pose proof (ls_ones_range15 (code_bits (tab i) + code_op (tab i)) ltac:(lia)) as O15;
    pose proof (code_bits_range (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) as Rb2;
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia);
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia);
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia);
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia;
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia;
    assert (B104 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    pose proof (shadow_of_range nx ltac:(lia)) as Rx; rewrite shadow_of_div in Rx;
    unfold SHB in H24, Rx;
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DNA; hide DNF;
    unfold ls_P2; symex_pc_lit.

  (* A08 speed kit step 7 (            ): ls_pull2's post-walk separation goals (`_ <= NF + 32 \/ NF + 32 + 8 <= _`: the 8-byte
     store at next against every later load), closed from the right pair of facts instead of sh_sep's / side's tries over
     the whole context; under `try`, a goal it does not close stays for the 11-15 sweeps. *)
  Local Ltac sep_nx I :=
    lazymatch goal with
    | |- ?x / 2 ^ 3 + 2147450881 <= NF + 32 \/ NF + 32 + 8 <= ?x / 2 ^ 3 + 2147450880 =>
        first [ apply (ShadowSym.sh_apart_sub P L NF 64 x (NF + 32) (NF + 32 + 8) AmP AmN);
                  first [ (clear - Hx HNF HP HL HPL; lia) | lia ]
              | apply (ShadowSym.sh_apart_sub A (4 * n) NF 64 x (NF + 32) (NF + 32 + 8) AmA AmN);
                  first [ (clear - Hix I HA HAn HNF; lia) | lia ]
              | apply (ShadowSym.sh_apart_sub S 7176 NF 64 x (NF + 32) (NF + 32 + 8) AmS AmN);
                  first [ (clear - HS HNF; lia) | lia ] ]
    | |- ?x / 2 ^ 3 + 2147450880 + 1 <= NF + 32 \/ NF + 32 + 8 <= ?x / 2 ^ 3 + 2147450880 =>
        replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia;
        first [ apply (ShadowSym.sh_apart_sub S 7176 NF 64 x (NF + 32) (NF + 32 + 8) AmS AmN);
                  first [ (clear - HS HNF; lia) | lia ]
              | apply (ShadowSym.sh_apart_sub A (4 * n) NF 64 x (NF + 32) (NF + 32 + 8) AmA AmN);
                  first [ (clear - Hix I HA HAn HNF; lia) | lia ]
              | apply (ShadowSym.sh_apart_sub P L NF 64 x (NF + 32) (NF + 32 + 8) AmP AmN);
                  first [ (clear - Hx HNF HP HL HPL; lia) | lia ] ]
    | |- _ <= NF + 32 \/ NF + 32 + 8 <= _ =>
        unfold lhd in DPN, DNS, DNA, DNF;
        clear - DPN DNS DNA DNF Hx Hix Hix I HAn HNF HA HFA HS HP HL; lia
    end.

  (*           (A08 helper, proof only): the post-walk sweep sentences `all: try ..` of each walk, word for word in
     their order, as ONE sentence PER GOAL `<g>: sweep_g Rk I0.` (last goal first; counts from goal-count       ):
     the same tactics on the same goals. Rk and I0 are proof-local, so they are arguments. First, shb_close: the
     shadow-address range goal of the entry load (`0 <= (A + m mod 2 ^ 64 / 2 ^ 30 + 1) / 2 ^ 3 + c /\ .. <= 2 ^ 64`;
     3.4-4.9 s u in side's whole-context lia at round a8d) from the mod bound, HA / HAn and the index facts Hix / I0
     (0 < n, so A < 2 ^ 47) only; I0 is proof-local, so it is the argument I. *)
  Local Ltac shb_close I :=
    lazymatch goal with
    | |- 0 <= (?a + ?m mod 2 ^ 64 / 2 ^ 30 + 1) / 2 ^ 3 + _ /\ (?a + ?m mod 2 ^ 64 / 2 ^ 30 + 1) / 2 ^ 3 + _ <= 2 ^ 64 =>
        let Hy := fresh "Hy" in let y := fresh "y" in
        pose proof (Z.mod_pos_bound m (2 ^ 64) ltac:(lia)) as Hy;
        set (y := m mod 2 ^ 64) in *; clearbody y;
        clear - Hy HA HAn Hix I; Z.div_mod_to_equations; lia
    end.
  Local Ltac sweep_g Rk I :=
    try (shb_close I);
    try exact Rk;
    try idx2;
    try (sep_nx I);
    try sh_rd;
    try sh_sep;
    try sh_sep1;
    try (lazymatch goal with |- acc_in _ _ => fail | |- _ => side end);
    try (ls_side TAB);
    try (idx2; symexF_acc);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ] end).

  Definition lp2_mem : word -> option BvBase.byte := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (nx + 1)).

  (*           (A08 helper, proof only;                ): ls_pull2's Qed (2.2-2.5 s u) split in two helper lemmas, each the
     statement of ls_pull2 with the case premise added and the case's proof script unchanged; ls_pull2 keeps its statement
     and Proof using list (same arity) and only dispatches. *)
  Lemma ls_pull2_k0 : forall hit : bool,
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))) <= bits + 8
     else bits + 8 < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) ->
    addr_ok nx 0 ->
    (exists bs, rdn s6a_segs M (zw (nx / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ls_P2) M s6a_rom)
                  (mkst R' (zw (if hit then ls_B2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_LenSym2b.ls_H2)) lp2_mem s6a_rom)
      /\ getr R' 27 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 20 = zw (bits + 8)
      /\ getr R' 21 = zw (have - 1)
      /\ getr R' 10 = zw (A + 4 * ls_idx2 (tab i) (hold + byte * 2 ^ bits))
      /\ getr R' 12 = zw (code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))))
      /\ (forall q, reg_in q [10; 11; 12; 18; 20; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H23 H24 H19 H26 H18 H27 H21 H20 H22 H25 HFA HNF HS HA HAn Hop Hbo Hh Hb Hhv Hby Hix HP HL HPL Hx
              DPN DNS DNA DNF AmF AmN AmS AmA AmP ZS ZA Zp Cnx Cby C424 C104 TAB WN Rf Rs Rsh RA RAsh Rn Rp Rpsh.
    intros hit Ht Hok Rk. pose proof (code_bits_range (tab i)).
    pose proof (code_val_range (tab i)).
    pose proof (code_op_range (tab i)).
    pose proof (ls_idx2_nonneg (tab i) (hold + byte * 2 ^ bits)) as I0.
    pose proof (ls_ones_range15 (code_bits (tab i) + code_op (tab i)) ltac:(lia)) as O15.
    pose proof (code_bits_range (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) as Rb2.
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; first [ (clear - Hby Hb P40 P0; nia) | nia ]).
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by first [ (clear - Hh Hby P40 P0; nia) | nia ].
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
    assert (B104 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range nx ltac:(lia)) as Rx.
    rewrite shadow_of_div in Rx.
    unfold SHB in H24, Rx.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DNA; hide DNF; unfold ls_P2; symex_pc_lit.
    unfold ls_B2, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_LenSym2b.ls_H2, lp2_mem.
    destruct hit.
    2: symexF_open s6a_segs lsL_C 60%nat [false; true; false; true]
          [RVal (EVar 43%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat);
           RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat)]
          [(9, EVar 32%nat); (23, EVar 33%nat); (25, ELit 2147450880); (19, EVar 34%nat); (27, EVar 35%nat);
           (18, EVar 36%nat); (20, EVar 36%nat); (21, EVar 37%nat); (22, EVar 38%nat); (24, EVar 39%nat);
           (26, EVar 40%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
           (38%nat, 2^15); (39%nat, 16); (40%nat, 65536); (43%nat, 2^47); (44%nat, 256); (45%nat, 2^60);
           (46%nat, 2^48); (47%nat, 256)]
          NoRegions [FA; NF + 32; (S + 120) / 2 ^ 3 + 2147450880; hold; bits; have;
                     Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i); code_val (tab i); 0; 0;
                     nx; byte; S + 120; A; code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1828))) M s6a_rom) R' HR Hfr Hms.
    7: sfo_acc_e. 15: sfo_acc_r. 14: sfo_acc_r. 13: sfo_acc_r. 12: sfo_acc_r. 11: sfo_acc_r. 10: sfo_acc_r.
    9: sfo_acc_r. 8: sfo_acc_r. 7: sfo_acc_r. 6: sfo_sok_e. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r.
    11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_fb. 4: sfo_vb_e.
    31: sfo_vb_r. 30: sfo_vb_r. 29: sfo_vb_r. 28: sfo_vb_r. 27: sfo_vb_r. 26: sfo_vb_r. 25: sfo_vb_r. 24: sfo_vb_r.
    23: sfo_vb_r. 22: sfo_vb_r. 21: sfo_vb_r. 20: sfo_vb_r. 19: sfo_vb_r. 18: sfo_vb_r. 17: sfo_vb_r. 16: sfo_vb_r.
    15: sfo_vb_r. 14: sfo_vb_r. 13: sfo_vb_r. 12: sfo_vb_r. 11: sfo_vb_r. 10: sfo_vb_r. 9: sfo_vb_r. 8: sfo_vb_r.
    7: sfo_vb_r. 6: sfo_vb_r. 5: sfo_vb_r. 4: sfo_vb_r. 3: sfo_pins. 2: sfo_sc_e. 20: sfo_sc_r. 19: sfo_sc_r.
    18: sfo_sc_r. 17: sfo_sc_r. 16: sfo_sc_r. 15: sfo_sc_r. 14: sfo_sc_r. 13: sfo_sc_r. 12: sfo_sc_r. 11: sfo_sc_r.
    10: sfo_sc_r. 9: sfo_sc_r. 8: sfo_sc_r. 7: sfo_sc_r. 6: sfo_sc_r. 5: sfo_sc_r. 4: sfo_sc_r. 3: sfo_sc_r.
    2: sfo_sc_r.
    1: symexF_open s6a_segs lsL_C 60%nat [false; true; false; false]
          [RVal (EVar 43%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat);
           RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat)]
          [(9, EVar 32%nat); (23, EVar 33%nat); (25, ELit 2147450880); (19, EVar 34%nat); (27, EVar 35%nat);
           (18, EVar 36%nat); (20, EVar 36%nat); (21, EVar 37%nat); (22, EVar 38%nat); (24, EVar 39%nat);
           (26, EVar 40%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
           (38%nat, 2^15); (39%nat, 16); (40%nat, 65536); (43%nat, 2^47); (44%nat, 256); (45%nat, 2^60);
           (46%nat, 2^48); (47%nat, 256)]
          NoRegions [FA; NF + 32; (S + 120) / 2 ^ 3 + 2147450880; hold; bits; have;
                     Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i); code_val (tab i); 0; 0;
                     nx; byte; S + 120; A; code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1828))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 14: sfo_acc_r. 13: sfo_acc_r. 12: sfo_acc_r. 11: sfo_acc_r. 10: sfo_acc_r. 9: sfo_acc_r.
    8: sfo_acc_r. 7: sfo_acc_r. 6: sfo_acc_r. 5: sfo_sok_e. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r.
    10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e.
    30: sfo_vb_r. 29: sfo_vb_r. 28: sfo_vb_r. 27: sfo_vb_r. 26: sfo_vb_r. 25: sfo_vb_r. 24: sfo_vb_r. 23: sfo_vb_r.
    22: sfo_vb_r. 21: sfo_vb_r. 20: sfo_vb_r. 19: sfo_vb_r. 18: sfo_vb_r. 17: sfo_vb_r. 16: sfo_vb_r. 15: sfo_vb_r.
    14: sfo_vb_r. 13: sfo_vb_r. 12: sfo_vb_r. 11: sfo_vb_r. 10: sfo_vb_r. 9: sfo_vb_r. 8: sfo_vb_r. 7: sfo_vb_r.
    6: sfo_vb_r. 5: sfo_vb_r. 4: sfo_vb_r. 3: sfo_vb_r. 2: sfo_pins. 1: sfo_sc_e. 19: sfo_sc_r. 18: sfo_sc_r.
    17: sfo_sc_r. 16: sfo_sc_r. 15: sfo_sc_r. 14: sfo_sc_r. 13: sfo_sc_r. 12: sfo_sc_r. 11: sfo_sc_r. 10: sfo_sc_r.
    9: sfo_sc_r. 8: sfo_sc_r. 7: sfo_sc_r. 6: sfo_sc_r. 5: sfo_sc_r. 4: sfo_sc_r. 3: sfo_sc_r. 2: sfo_sc_r.
    1: sfo_sc_r.
    30: sweep_g Rk I0. 29: sweep_g Rk I0. 28: sweep_g Rk I0. 27: sweep_g Rk I0. 26: sweep_g Rk I0. 25: sweep_g Rk I0.
    24: sweep_g Rk I0. 23: sweep_g Rk I0. 22: sweep_g Rk I0. 21: sweep_g Rk I0. 20: sweep_g Rk I0. 19: sweep_g Rk I0.
    18: sweep_g Rk I0. 17: sweep_g Rk I0. 16: sweep_g Rk I0. 15: sweep_g Rk I0. 14: sweep_g Rk I0. 13: sweep_g Rk I0.
    12: sweep_g Rk I0. 11: sweep_g Rk I0. 10: sweep_g Rk I0. 9: sweep_g Rk I0. 8: sweep_g Rk I0. 7: sweep_g Rk I0.
    6: sweep_g Rk I0. 5: sweep_g Rk I0. 4: sweep_g Rk I0. 3: sweep_g Rk I0. 2: sweep_g Rk I0. 1: sweep_g Rk I0.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LP20" G end.
    2: (exists R'; split; [hms Hms|];
          (split; [regv HR (27%bv : reg)|]); (split; [regv HR (18%bv : reg)|]); (split; [regv HR (20%bv : reg)|]);
          (split; [regv HR (21%bv : reg)|]); (split; [regv HR (10%bv : reg)|]); (split; [regv HR (12%bv : reg)|]);
          fr_done Hfr).
    1: (exists R'; split; [hms Hms|];
          (split; [regv HR (27%bv : reg)|]); (split; [regv HR (18%bv : reg)|]); (split; [regv HR (20%bv : reg)|]);
          (split; [regv HR (21%bv : reg)|]); (split; [regv HR (10%bv : reg)|]); (split; [regv HR (12%bv : reg)|]);
          fr_done Hfr).
  Qed.

  Lemma ls_pull2_k1 : forall hit : bool,
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))) <= bits + 8
     else bits + 8 < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) ->
    forall k : Z, 0 <= k < 8 -> addr_ok nx k ->
    (exists bs, rdn s6a_segs M (zw (nx / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k) ->
    k <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ls_P2) M s6a_rom)
                  (mkst R' (zw (if hit then ls_B2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_LenSym2b.ls_H2)) lp2_mem s6a_rom)
      /\ getr R' 27 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 20 = zw (bits + 8)
      /\ getr R' 21 = zw (have - 1)
      /\ getr R' 10 = zw (A + 4 * ls_idx2 (tab i) (hold + byte * 2 ^ bits))
      /\ getr R' 12 = zw (code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))))
      /\ (forall q, reg_in q [10; 11; 12; 18; 20; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H23 H24 H19 H26 H18 H27 H21 H20 H22 H25 HFA HNF HS HA HAn Hop Hbo Hh Hb Hhv Hby Hix HP HL HPL Hx
              DPN DNS DNA DNF AmF AmN AmS AmA AmP ZS ZA Zp Cnx Cby C424 C104 TAB WN Rf Rs Rsh RA RAsh Rn Rp Rpsh.
    intros hit Ht k Hk Hok Rk Hk0. pose proof (code_bits_range (tab i)).
    pose proof (code_val_range (tab i)).
    pose proof (code_op_range (tab i)).
    pose proof (ls_idx2_nonneg (tab i) (hold + byte * 2 ^ bits)) as I0.
    pose proof (ls_ones_range15 (code_bits (tab i) + code_op (tab i)) ltac:(lia)) as O15.
    pose proof (code_bits_range (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) as Rb2.
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; first [ (clear - Hby Hb P40 P0; nia) | nia ]).
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by first [ (clear - Hh Hby P40 P0; nia) | nia ].
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
    assert (B104 : 0 <= (S + 120) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range nx ltac:(lia)) as Rx.
    rewrite shadow_of_div in Rx.
    unfold SHB in H24, Rx.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DNA; hide DNF; unfold ls_P2; symex_pc_lit.
    unfold ls_B2, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_LenSym2b.ls_H2, lp2_mem.
    pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    destruct hit.
    2: symexF_open s6a_segs lsL_C 60%nat [true; true; true; false; true]
          [RVal (EVar 43%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat);
           RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat)]
          [(9, EVar 32%nat); (23, EVar 33%nat); (25, ELit 2147450880); (19, EVar 34%nat); (27, EVar 35%nat);
           (18, EVar 36%nat); (20, EVar 36%nat); (21, EVar 37%nat); (22, EVar 38%nat); (24, EVar 39%nat);
           (26, EVar 40%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
           (38%nat, 2^15); (39%nat, 16); (40%nat, 65536); (41%nat, 8); (43%nat, 2^47); (44%nat, 256);
           (45%nat, 2^60); (46%nat, 2^48); (47%nat, 256)]
          NoRegions [FA; NF + 32; (S + 120) / 2 ^ 3 + 2147450880; hold; bits; have;
                     Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i); code_val (tab i); k; 0;
                     nx; byte; S + 120; A; code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1828))) M s6a_rom) R' HR Hfr Hms.
    7: sfo_acc_e. 15: sfo_acc_r. 14: sfo_acc_r. 13: sfo_acc_r. 12: sfo_acc_r. 11: sfo_acc_r. 10: sfo_acc_r.
    9: sfo_acc_r. 8: sfo_acc_r. 7: sfo_acc_r. 6: sfo_sok_e. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r.
    11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_fb. 4: sfo_vb_e.
    33: sfo_vb_r. 32: sfo_vb_r. 31: sfo_vb_r. 30: sfo_vb_r. 29: sfo_vb_r. 28: sfo_vb_r. 27: sfo_vb_r. 26: sfo_vb_r.
    25: sfo_vb_r. 24: sfo_vb_r. 23: sfo_vb_r. 22: sfo_vb_r. 21: sfo_vb_r. 20: sfo_vb_r. 19: sfo_vb_r. 18: sfo_vb_r.
    17: sfo_vb_r. 16: sfo_vb_r. 15: sfo_vb_r. 14: sfo_vb_r. 13: sfo_vb_r. 12: sfo_vb_r. 11: sfo_vb_r. 10: sfo_vb_r.
    9: sfo_vb_r. 8: sfo_vb_r. 7: sfo_vb_r. 6: sfo_vb_r. 5: sfo_vb_r. 4: sfo_vb_r. 3: sfo_pins. 2: sfo_sc_e.
    21: sfo_sc_r. 20: sfo_sc_r. 19: sfo_sc_r. 18: sfo_sc_r. 17: sfo_sc_r. 16: sfo_sc_r. 15: sfo_sc_r. 14: sfo_sc_r.
    13: sfo_sc_r. 12: sfo_sc_r. 11: sfo_sc_r. 10: sfo_sc_r. 9: sfo_sc_r. 8: sfo_sc_r. 7: sfo_sc_r. 6: sfo_sc_r.
    5: sfo_sc_r. 4: sfo_sc_r. 3: sfo_sc_r. 2: sfo_sc_r.
    1: symexF_open s6a_segs lsL_C 60%nat [true; true; true; false; false]
          [RVal (EVar 43%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat);
           RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat)]
          [(9, EVar 32%nat); (23, EVar 33%nat); (25, ELit 2147450880); (19, EVar 34%nat); (27, EVar 35%nat);
           (18, EVar 36%nat); (20, EVar 36%nat); (21, EVar 37%nat); (22, EVar 38%nat); (24, EVar 39%nat);
           (26, EVar 40%nat)]
          [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
           (38%nat, 2^15); (39%nat, 16); (40%nat, 65536); (41%nat, 8); (43%nat, 2^47); (44%nat, 256);
           (45%nat, 2^60); (46%nat, 2^48); (47%nat, 256)]
          NoRegions [FA; NF + 32; (S + 120) / 2 ^ 3 + 2147450880; hold; bits; have;
                     Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i); code_val (tab i); k; 0;
                     nx; byte; S + 120; A; code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))]
          NoVals F0 F0' RNG
          (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1828))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 14: sfo_acc_r. 13: sfo_acc_r. 12: sfo_acc_r. 11: sfo_acc_r. 10: sfo_acc_r. 9: sfo_acc_r.
    8: sfo_acc_r. 7: sfo_acc_r. 6: sfo_acc_r. 5: sfo_sok_e. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r.
    10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r. 4: sfo_fb. 3: sfo_vb_e.
    32: sfo_vb_r. 31: sfo_vb_r. 30: sfo_vb_r. 29: sfo_vb_r. 28: sfo_vb_r. 27: sfo_vb_r. 26: sfo_vb_r. 25: sfo_vb_r.
    24: sfo_vb_r. 23: sfo_vb_r. 22: sfo_vb_r. 21: sfo_vb_r. 20: sfo_vb_r. 19: sfo_vb_r. 18: sfo_vb_r. 17: sfo_vb_r.
    16: sfo_vb_r. 15: sfo_vb_r. 14: sfo_vb_r. 13: sfo_vb_r. 12: sfo_vb_r. 11: sfo_vb_r. 10: sfo_vb_r. 9: sfo_vb_r.
    8: sfo_vb_r. 7: sfo_vb_r. 6: sfo_vb_r. 5: sfo_vb_r. 4: sfo_vb_r. 3: sfo_vb_r. 2: sfo_pins. 1: sfo_sc_e.
    20: sfo_sc_r. 19: sfo_sc_r. 18: sfo_sc_r. 17: sfo_sc_r. 16: sfo_sc_r. 15: sfo_sc_r. 14: sfo_sc_r. 13: sfo_sc_r.
    12: sfo_sc_r. 11: sfo_sc_r. 10: sfo_sc_r. 9: sfo_sc_r. 8: sfo_sc_r. 7: sfo_sc_r. 6: sfo_sc_r. 5: sfo_sc_r.
    4: sfo_sc_r. 3: sfo_sc_r. 2: sfo_sc_r. 1: sfo_sc_r.
    30: sweep_g Rk I0. 29: sweep_g Rk I0. 28: sweep_g Rk I0. 27: sweep_g Rk I0. 26: sweep_g Rk I0. 25: sweep_g Rk I0.
    24: sweep_g Rk I0. 23: sweep_g Rk I0. 22: sweep_g Rk I0. 21: sweep_g Rk I0. 20: sweep_g Rk I0. 19: sweep_g Rk I0.
    18: sweep_g Rk I0. 17: sweep_g Rk I0. 16: sweep_g Rk I0. 15: sweep_g Rk I0. 14: sweep_g Rk I0. 13: sweep_g Rk I0.
    12: sweep_g Rk I0. 11: sweep_g Rk I0. 10: sweep_g Rk I0. 9: sweep_g Rk I0. 8: sweep_g Rk I0. 7: sweep_g Rk I0.
    6: sweep_g Rk I0. 5: sweep_g Rk I0. 4: sweep_g Rk I0. 3: sweep_g Rk I0. 2: sweep_g Rk I0. 1: sweep_g Rk I0.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LP21" G end.
    2: (exists R'; split; [hms Hms|];
          (split; [regv HR (27%bv : reg)|]); (split; [regv HR (18%bv : reg)|]); (split; [regv HR (20%bv : reg)|]);
          (split; [regv HR (21%bv : reg)|]); (split; [regv HR (10%bv : reg)|]); (split; [regv HR (12%bv : reg)|]);
          fr_done Hfr).
    1: (exists R'; split; [hms Hms|];
          (split; [regv HR (27%bv : reg)|]); (split; [regv HR (18%bv : reg)|]); (split; [regv HR (20%bv : reg)|]);
          (split; [regv HR (21%bv : reg)|]); (split; [regv HR (10%bv : reg)|]); (split; [regv HR (12%bv : reg)|]);
          fr_done Hfr).
  Qed.

  Lemma ls_pull2 : forall hit : bool,
    (if hit then code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))) <= bits + 8
     else bits + 8 < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ls_P2) M s6a_rom)
                  (mkst R' (zw (if hit then ls_B2 else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA.IbA_LenSym2b.ls_H2)) lp2_mem s6a_rom)
      /\ getr R' 27 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 20 = zw (bits + 8)
      /\ getr R' 21 = zw (have - 1)
      /\ getr R' 10 = zw (A + 4 * ls_idx2 (tab i) (hold + byte * 2 ^ bits))
      /\ getr R' 12 = zw (code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))))
      /\ (forall q, reg_in q [10; 11; 12; 18; 20; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H23 H24 H19 H26 H18 H27 H21 H20 H22 H25 HFA HNF HS HA HAn Hop Hbo Hh Hb Hhv Hby Hix HP HL HPL Hx
              DPN DNS DNA DNF AmF AmN AmS AmA AmP ZS ZA Zp Cnx Cby C424 C104 TAB WN Rf Rs Rsh RA RAsh Rn Rp Rpsh.
    intros hit Ht.
    destruct (sh_byte s6a_segs M P L nx Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0];
      [exact (ls_pull2_k0 hit Ht Hok Rk) | exact (ls_pull2_k1 hit Ht k Hk Hok Rk Hk0)].
  Qed.
End Pull2.
End FXG.
