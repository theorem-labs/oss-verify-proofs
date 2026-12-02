(* inflateBack, distance code, second-level table: from the second-level entry, one input byte is pulled into the bit
   buffer and the second-level index is looked up again; the run ends at the hit exit (the code fits the bits now held) or
   the miss exit. The walk lemmas cover the byte's shadow value 0 and a partial granule, each with the hit and the miss. *)














From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym2b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LenS1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Di1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Di2a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.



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
Local Ltac divlia := first [ (keep_arith; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; symexF_acc_div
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
                    [exact H | reflexivity | lia | divlia]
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
            [exact H | reflexivity | lia | divlia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
Local Ltac sfo_sc0 := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_pins0 := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_vb0 := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_fb0 := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]).
Local Ltac sfo_sok0 := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_acc0 := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac sums_small :=
  repeat match goal with |- context [(?a + ?b) mod 2 ^ 64] => rewrite (Z.mod_small (a + b) (2 ^ 64)) by lia end.
(* the new index after the byte: the pull forms first, then hold' by value *)
Local Ltac idx2p :=
  sums_small;
  rewrite ?ls_idx2_pull by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_plain_pull by lia;
  try match goal with H : zalu ALU_SLL _ _ = _ |- _ => rewrite !H end;
  try match goal with H : ?a + ?b = ?b + ?a |- _ => rewrite !H end;
  rewrite ?ls_idx2_core by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_plain_core by lia;
  rewrite ?zalu_sll_small by lia; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx2p;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = _ mod 2 ^ 16 =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ctab_read_lo16 s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac ub_null :=
  idx2p;
  lazymatch goal with
  | |- Z.lxor (if 0 <? ?d then 1 else 0) (if ?t <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec 0 d); [| lia]; destruct (Z.ltb_spec t 1); [lia|]; cbn; discriminate
  end.
Local Ltac allside TAB :=
  try idx2p; try sh_rd; try sh_sep; try sh_sep1; try side; try (ls_side TAB); try (idx2p; symexF_acc);
  try (idx2p; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; lia);
  try ub_null;
  try (lazymatch goal with |- context [_ / 2 ^ 3] => divlia end).
Local Ltac regp HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [ reflexivity
        | idx2p; f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia
        | idx2p; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; f_equal; lia
        | match goal with |- ?G => idtac "REGP" r G end; fail ].

Section Pull2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF S D n i hold bits have nx byte P L : Z)
            (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H17 : getr R 17 = zw (NF + 32).
  Hypothesis H28 : getr R 28 = zw 2.
  Hypothesis H23 : getr R 23 = zw SHB.
  Hypothesis H22 : getr R 22 = zw ((S + 128) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 25 = zw hold.
  Hypothesis H20 : getr R 20 = zw bits.
  Hypothesis H21 : getr R 21 = zw (bits - code_bits (tab i)).
  Hypothesis H24 : getr R 24 = zw have.
  Hypothesis H27 : getr R 27 = zw (Z.ones (code_bits (tab i) + code_op (tab i))).
  Hypothesis H26 : getr R 26 = zw (code_bits (tab i)).
  Hypothesis H18 : getr R 18 = zw (code_val (tab i)).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HD : 0 < D.
  Hypothesis HDn : D + 4 * n <= 2 ^ 47.
  Hypothesis Hop : 1 <= code_op (tab i) <= 15.
  Hypothesis Hbo : code_bits (tab i) + code_op (tab i) <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 40.
  Hypothesis Hcb : code_bits (tab i) <= bits.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Hix : ls_idx2 (tab i) (hold + byte * 2 ^ bits) < n.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= nx < P + L.
  Hypothesis Hnx0 : 0 < nx.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DND : NF + 40 <= D \/ D + 4 * n <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 504 <= NF + 32.
  Hypothesis AmF : amem_rng FA 504.
  Hypothesis AmN : amem_rng NF 64.
  Hypothesis AmS : amem_rng S 7176.
  Hypothesis AmD : amem_rng D (4 * n).
  Hypothesis AmP : amem_rng P L.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZD : shz0 s6a_segs M D (4 * n).
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : cell s6a_segs M nx 1 byte.
  Hypothesis C240 : cell s6a_segs M (FA + 240) 8 (S + 128).
  Hypothesis C112S : cell s6a_segs M (S + 128) 8 D.
  Hypothesis TAB : cells s6a_segs M D 4 4 n tab.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis Rf : rng RNG FA 504.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RD : rng RNG D (4 * n).
  Hypothesis RDsh : rng RNG (D / 2 ^ 3 + 2147450880) ((D + 4 * n - 1) / 2 ^ 3 - D / 2 ^ 3 + 1).
  Hypothesis Rn : rng RNG (NF + 32) 8.
  Hypothesis Rp : rng RNG P L.
  Hypothesis Rpsh : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  (* the separation goals the 8-byte store at next leaves against every later load (the ASan twin's p2_sep) *)
  Local Ltac p2_sep I :=
    lazymatch goal with
    | |- ?x / 2 ^ 3 + 2147450881 <= NF + 32 \/ NF + 32 + 8 <= ?x / 2 ^ 3 + 2147450880 =>
        first [ apply (sh_apart_sub P L NF 64 x (NF + 32) (NF + 32 + 8) AmP AmN);
                  first [ (clear - Hx HNF HP HL HPL; lia) | lia ]
              | apply (sh_apart_sub D (4 * n) NF 64 x (NF + 32) (NF + 32 + 8) AmD AmN);
                  first [ (clear - I Hix HD HDn HNF; lia) | lia ]
              | apply (sh_apart_sub S 7176 NF 64 x (NF + 32) (NF + 32 + 8) AmS AmN);
                  first [ (clear - HS HNF; lia) | lia ] ]
    | |- ?x / 2 ^ 3 + 2147450880 + 1 <= NF + 32 \/ NF + 32 + 8 <= ?x / 2 ^ 3 + 2147450880 =>
        replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia;
        first [ apply (sh_apart_sub S 7176 NF 64 x (NF + 32) (NF + 32 + 8) AmS AmN);
                  first [ (clear - HS HNF; lia) | lia ]
              | apply (sh_apart_sub D (4 * n) NF 64 x (NF + 32) (NF + 32 + 8) AmD AmN);
                  first [ (clear - I Hix HD HDn HNF; lia) | lia ]
              | apply (sh_apart_sub P L NF 64 x (NF + 32) (NF + 32 + 8) AmP AmN);
                  first [ (clear - Hx HNF HP HL HPL; lia) | lia ] ]
    | |- _ <= NF + 32 \/ NF + 32 + 8 <= _ =>
        unfold lhd in DPN, DNS, DND, DNF;
        clear - DPN DNS DND DNF Hx Hix I HDn HNF HD HFA HS HP HL; lia
    | |- 0 <= _ /\ _ <= 2 ^ 64 =>
        first [ (clear - I Hix HD HDn; split; lia)
              | (clear - I Hix HD HDn; Z.div_mod_to_equations; split; lia) ]
    end.
  

  Local Ltac nope := match goal with |- ?G => idtac "SDLEFT" G end; fail.
  (* the walk's index expression, by the three equations p2preC proves once per walk (cheap syntactic rewrites) *)
  Local Ltac ixr E1 E2 E3 := rewrite ?E1; rewrite ?E2; rewrite ?E3.
  Local Ltac sd2b I Rk :=
    lazymatch goal with
    | |- @ex (bvmap _ _) _ => idtac
    | |- _ <= NF + 32 \/ NF + 32 + 8 <= _ =>
        first [ solve [idx2p; p2_sep I] | solve [p2_sep I] | solve [allside TAB] | solve [symex_auto; allside TAB] | nope ]
    | |- 0 <= _ /\ _ <= 2 ^ 64 =>
        first [ solve [idx2p; p2_sep I] | solve [p2_sep I] | solve [allside TAB] | solve [symex_auto; allside TAB] | nope ]
    | |- acc_in _ (zw ?E, _) =>
        lazymatch E with
        | context [zaluw] => first [ solve [idx2p; symexF_acc] | solve [symexF_acc] | solve [allside TAB] | nope ]
        | _ => first [ solve [symexF_acc] | solve [idx2p; symexF_acc] | solve [allside TAB] | nope ]
        end
    | |- @ex (list _) _ => first [ exact Rk | solve [allside TAB] | solve [symex_auto; allside TAB] | nope ]
    | |- Z.lxor _ _ <> 0 => first [ solve [ub_null] | solve [allside TAB] | nope ]
    | |- context [Z.lor] =>
        first [ solve [idx2p; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.here_bits_lo16; lia]
              | solve [allside TAB] | nope ]
    | |- _ /\ _ =>
        first [ solve [split; [lia|]; split; [lia|]; symex_auto] | solve [split; [lia|]; symex_auto]
              | solve [idx2p; p2_sep I] | solve [symex_auto; allside TAB] | solve [allside TAB] | nope ]
    | |- _ => first [ exact Rk | solve [symex_auto] | solve [allside TAB] | solve [symex_auto; allside TAB]
                    | solve [idx2p; p2_sep I] | nope ]
    end.
  Local Ltac sd2 I Rk E1 E2 E3 :=
    lazymatch goal with
    | |- @ex (bvmap _ _) _ => idtac
    | |- context [zaluw] => ixr E1 E2 E3; sd2b I Rk
    | |- _ => sd2b I Rk
    end.

  Definition dp2_mem : word -> option BvBase.byte := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (nx + 1)).

  (* the walk from dist_P2: dirs, the read of nx's shadow byte (0, or k) and its value *)
  Local Ltac p2run dirs kr kv :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF_open s6a_segs dsL_C 80%nat dirs
      [RVal (EVar 43%nat); kr; RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat);
       RVal (ELit 0); RVal (ELit 0); RVal (EVar 47%nat); RVal (EVar 48%nat)]
      [(9, EVar 32%nat); (17, EVar 33%nat); (28, ELit 2); (23, ELit 2147450880); (22, EVar 34%nat); (25, EVar 35%nat);
       (20, EVar 36%nat); (21, EVar 37%nat); (24, EVar 38%nat); (27, EVar 39%nat); (26, EVar 40%nat); (18, EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 41); (38%nat, 2^31);
       (39%nat, 2^15); (40%nat, 16); (41%nat, 2^16); (42%nat, 8); (43%nat, 2^47); (44%nat, 256); (45%nat, 2^60);
       (46%nat, 2^48); (47%nat, 2^16); (48%nat, 2^16)]
      NoRegions [FA; NF + 32; (S + 128) / 2 ^ 3 + 2147450880; hold; bits; bits - code_bits (tab i); have;
                 Z.ones (code_bits (tab i) + code_op (tab i)); code_bits (tab i); code_val (tab i); kv;
                 nx; byte; S + 128; D;
                 code_val (tab (code_val (tab i) + Z.shiftr (BITSv (hold + byte * 2 ^ bits) (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))));
                 tab (code_val (tab i) + Z.shiftr (BITSv (hold + byte * 2 ^ bits) (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))) mod 2 ^ 16]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1fc0))) M s6a_rom) R' HR Hfr Hms.

  (* ds_pull2's conclusion for one exit *)
  Definition p2_post (hit : bool) : Prop :=
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_P2) M s6a_rom)
                  (mkst R' (zw (if hit then dist_B2 else dist_H2)) dp2_mem s6a_rom)
      /\ getr R' 25 = zw (hold + byte * 2 ^ bits) /\ getr R' 21 = zw (bits + 8 - code_bits (tab i))
      /\ getr R' 20 = zw (bits + 8) /\ getr R' 24 = zw (have - 1)
      /\ getr R' 10 = zw (here32 (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))))
      /\ getr R' 12 = zw (here32 (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))) / 2 ^ 8)
      /\ getr R' 11 = zw (code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))))
      /\ (forall q, reg_in q [10; 11; 12; 13; 20; 21; 24; 25]%bv = false -> getr R' q = getr R q).
  Local Ltac p2preA :=
    pose proof (code_bits_range (tab i)) as Rcb; pose proof (code_val_range (tab i)) as Rcv; pose proof (code_op_range (tab i)) as Rco; pose proof (ls_idx2_nonneg (tab i) (hold + byte * 2 ^ bits)) as I0; pose proof (ls_ones_range15 (code_bits (tab i) + code_op (tab i)) ltac:(lia)) as O15; pose proof (code_bits_range (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) as Rb2; pose proof (code_val_range (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits)))) as Rv2; pose proof (Z.mod_pos_bound (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))) (2 ^ 16) ltac:(lia)) as Rlo2.
  Local Ltac p2preA2 :=
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia); assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia); assert (Bb : 0 <= byte * 2 ^ bits <= 255 * 2 ^ 40) by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg; lia]).
  Local Ltac p2preA3 :=
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; lia); assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by lia; assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia; assert (B128 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  Local Ltac p2preB :=
    pose proof (shadow_of_range nx ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in H23, Rx; let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DND; hide DNF; unfold dist_P2, dist_B2, dist_H2, dp2_mem, here32; unfold ls_idx2 in *; symex_pc_lit; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_small (hold + byte * 2 ^ bits) (code_bits (tab i) + code_op (tab i)) (code_bits (tab i)) (code_val (tab i)) ltac:(lia) ltac:(lia) ltac:(lia)) as Hsm.
  (* the index once: the walk's form of it (zaluw ..) = J, J mod 2 ^ 32 = J, the `sll 32; srl 30` form = 4 * J *)
  Local Ltac p2preC :=
    assert (EIX : zaluw ALU_SRL (Z.land (zalu ALU_SLL byte bits + hold) (Z.ones (code_bits (tab i) + code_op (tab i)))) (code_bits (tab i)) + code_val (tab i)
                  = code_val (tab i) + Z.shiftr (BITSv (hold + byte * 2 ^ bits) (code_bits (tab i) + code_op (tab i))) (code_bits (tab i)))
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idx2_plain_pull; lia);
    assert (EJ : (code_val (tab i) + Z.shiftr (BITSv (hold + byte * 2 ^ bits) (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))) mod 2 ^ 32
                 = code_val (tab i) + Z.shiftr (BITSv (hold + byte * 2 ^ bits) (code_bits (tab i) + code_op (tab i))) (code_bits (tab i)))
      by (apply Z.mod_small; lia);
    assert (EJ4 : ((code_val (tab i) + Z.shiftr (BITSv (hold + byte * 2 ^ bits) (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))) * 2 ^ 32) mod 2 ^ 64 / 2 ^ 30
                  = 4 * (code_val (tab i) + Z.shiftr (BITSv (hold + byte * 2 ^ bits) (code_bits (tab i) + code_op (tab i))) (code_bits (tab i))))
      by (rewrite Z.mod_small by lia; change (2 ^ 32) with (2 ^ 2 * 2 ^ 30); rewrite Z.mul_assoc, Z.div_mul by lia; lia).

  (* ld a0,0(a7) [nx]; add a1,a0,1; bltu a1,t3 (not taken: UBSan, nx + 1 >= 2); sd a1,0(a7); li a1,63; bltu a1,s4
     (not taken: UBSan, bits <= 63); the shadow of nx (lb; bnez: 0, or a partial granule `and a2,a0,7; blt a2,a1`);
     lbu [0] (&distcode's shadow, s6); bnez (not taken); lbu a0,0(a0) [the byte]; sll a0,a0,s4; add s9,a0,s9;
     ld a0,240(s1) [S + 128]; ld a1,0(a0) [D]; and a0,s9,s11; srlw a0,a0,s10; add a0,a0,s2; sll a2,a0,32;
     srl a0,a2,30; add a0,a0,a1; bltu a0,a1 (not taken); addw s8,s8,-1; srl a2,a2,32; snez a3,a1; seqz a0,a0;
     xor a0,a3,a0; add s5,s5,8; add s4,s4,8; bnez a0 (taken, to + 0x1f50); then IbA_DistSym2a.ds_link's lookup:
     sll a0,a2,2; add a0,a1,a0; lb [0]; bnez; lb [0]; bnez; lhu a1,2(a0); lhu a0,0(a0); ..; bgeu s4,a1 (hit: to
     + 0x2070; miss: + 0x1f9c) *)
  (** one trip of the second loop with input left (have <> 0): next + 1 to its slot, hold += byte << bits, bits + 8 in
      s4 and s5 (s5 keeps bits minus the link's bits), have - 1, the second-level entry at the new index; to dist_B2
      when it fits, else back to dist_H2; a0 = the entry by value, a2 = it >> 8, a1 = the two bit counts *)
  Lemma ds_pull2_kh : forall k, 0 <= k < 8 -> k <> 0 -> addr_ok nx k -> (exists bs, rdn s6a_segs M (zw (nx / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k) -> code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))) <= bits + 8 -> p2_post true.
  Proof using H9 H17 H28 H23 H22 H25 H20 H21 H24 H27 H26 H18 HFA HNF HS HD HDn Hop Hbo Hh Hb Hcb Hhv Hby Hix
              HP HL HPL Hx Hnx0 DPN DNS DND DNF AmF AmN AmS AmD AmP ZS ZD Zp Cnx Cby C240 C112S TAB WN
              Rf Rs Rsh RD RDsh Rn Rp Rpsh.
    intros k Hk Hk0 Hok Rk Ht. unfold p2_post. p2preA. p2preA2. p2preA3. p2preB. p2preC.
    pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    p2run [false; false; true; true; false; false; true; false; false; true] (RVal (EVar 42%nat)) k.
    6: sfo_acc0. 5: sfo_sok0. 4: sfo_fb0. 3: sfo_vb0. 2: sfo_pins0. 1: sfo_sc0.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    all: lazymatch goal with |- @ex (bvmap _ _) _ => idtac | |- ?G => idtac "LEFT-PKH" G end.
    exists R'. split; [hms Hms|].
    split; [regp HR (25%bv : reg)|]. split; [regp HR (21%bv : reg)|]. split; [regp HR (20%bv : reg)|].
    split; [regp HR (24%bv : reg)|]. split; [regp HR (10%bv : reg)|]. split; [regp HR (12%bv : reg)|].
    split; [regp HR (11%bv : reg)|].
    fr_done Hfr.
  Qed.

  Lemma ds_pull2_km : forall k, 0 <= k < 8 -> k <> 0 -> addr_ok nx k -> (exists bs, rdn s6a_segs M (zw (nx / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k) -> bits + 8 < code_bits (tab i) + code_bits (tab (ls_idx2 (tab i) (hold + byte * 2 ^ bits))) -> p2_post false.
  Proof using H9 H17 H28 H23 H22 H25 H20 H21 H24 H27 H26 H18 HFA HNF HS HD HDn Hop Hbo Hh Hb Hcb Hhv Hby Hix
              HP HL HPL Hx Hnx0 DPN DNS DND DNF AmF AmN AmS AmD AmP ZS ZD Zp Cnx Cby C240 C112S TAB WN
              Rf Rs Rsh RD RDsh Rn Rp Rpsh.
    intros k Hk Hk0 Hok Rk Ht. unfold p2_post. p2preA. p2preA2. p2preA3. p2preB. p2preC.
    pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
    p2run [false; false; true; true; false; false; true; false; false; false] (RVal (EVar 42%nat)) k.
    6: sfo_acc0. 5: sfo_sok0. 4: sfo_fb0. 3: sfo_vb0. 2: sfo_pins0. 1: sfo_sc0.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4. 1: sd2 I0 Rk EIX EJ EJ4.
    all: lazymatch goal with |- @ex (bvmap _ _) _ => idtac | |- ?G => idtac "LEFT-PKM" G end.
    exists R'. split; [hms Hms|].
    split; [regp HR (25%bv : reg)|]. split; [regp HR (21%bv : reg)|]. split; [regp HR (20%bv : reg)|].
    split; [regp HR (24%bv : reg)|]. split; [regp HR (10%bv : reg)|]. split; [regp HR (12%bv : reg)|].
    split; [regp HR (11%bv : reg)|].
    fr_done Hfr.
  Qed.

End Pull2.
End FXG.
