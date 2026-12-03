(*                      (helper under                                , owner          ;            's assignment;     OK
                         by Envoy): D17b/DUAU/Tr2/J6BA/IbA_DistSym1b.v, a FRESH AU RE-WALK of the Both J6BA/IbA_DistSym1b,
   whose 11-15 text is replay-REFUSED and was never opened. AU = the 11-15 Both code up to layout (         's
                                  ), so the walk is read off the AU listing           ibdis/dis/inflateBack.au.dis.
   SOURCES (each passed the five-pattern guard before it was read):
   - the statement: RECONSTRUCTED from the readable Both user IbA_DistSym3a (      Both/J6BA; its ds_pull calls l.201 /
     l.232, the hypotheses it passes l.111-194, its ds_loop1 goal l.57-109) and the readable Both deps IbCtx6a,
     IbFp6a, IbA_LenTaba, IbA_DistPre, IbA_DistSym1a (                                                  );
   - the engine kit and the strategy: the placed ASan twin                                                     
     (md5                                 ; strategy only, not its numbers);
   - the entry lookup's closers: the Both IbA_DistSym1a (ls_side's lo16 / val cases, here32_bits, the NULL check).
   THE WALK (AU, function-relative): the pull dist_P = inflateBack + 0x1e34 (dist_H's `bnez s8` target; in()'s return
   falls through): next (a7 = NF + 32) loaded, `next + 1 >= 2` checked (t3 = 2), next + 1 stored; the shift check
   bits <= 63; the byte's shadow (0, or a partial granule the byte lies in); the shadow of S + 140 through s2; the byte;
   &distbits from frame 184 and distbits; hold s9 += byte << s4; have s8 - 1; s5, s4 += 8; distbits < 32 to + 0x1d88:
   &distcode from frame 240 (shadow through s6), distcode, the entry at BITS(distbits) with the wrap and the
   NULL-consistency checks, its two shadow checks, the entry as two u16 (a0 = here32, s3 = here32 >> 8, s10 =
   here.bits); `bgeu s4,s10` to dist_B (hit), else dist_H (miss). Registers: hold x25, bits x21 and its copy x20,
   have x24, the shadow base x23, FA x9, NF + 32 x17, t3 = 2 x28, (S + 140)'s shadow x18; frame 504. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LenS1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*     , text-local *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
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
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); symex_auto.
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
        | match goal with H : lhd ?P |- _ => let D := fresh in assert (D : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let D := fresh in let B := fresh in assert (D : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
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
Local Ltac idx :=
  try match goal with H : zalu ALU_SLL _ _ = _ |- _ => rewrite !H end;
  try match goal with H : ?a + ?b = ?b + ?a |- _ => rewrite !H end;
  rewrite ?ls_idx0_probe, ?ls_idx0_probe' by lia; rewrite ?Z.mod_small by lia.
Local Ltac ls_side TAB :=
  idx;
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.ctab_read_val s6a_segs _ _ _ _ _ _ TAB); lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = _ mod 2 ^ 16 =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ctab_read_lo16 s6a_segs _ _ _ _ _ _ TAB); lia
  end.
(* both / AU: the UBSan NULL-consistency check on the entry's address (IbA_DistSym1a's closer, at the pulled hold) *)
Local Ltac null_ok :=
  lazymatch goal with
  | |- Z.lxor (if 0 <? ?D then 1 else 0) _ <> 0 =>
      destruct (Z.ltb_spec 0 D); [| lia];
      match goal with |- context [if ?e <? 1 then _ else _] => destruct (Z.ltb_spec e 1); [lia|] end;
      cbn; discriminate
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | idx; f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition dist_P : Z := (addr! (AddrAU.f_inflateBack + 0x1e34)).   (* AU: the pull (dist_H's `bnez s8` target) *)
Definition dsP_C : cfg := CFG [] [] [] [dist_B; dist_H] [].

Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF S D n hold bits have nx byte db P L : Z)
            (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9  : getr R 9 = zw FA.
  Hypothesis H17 : getr R 17 = zw (NF + 32).
  Hypothesis H28 : getr R 28 = zw 2.
  Hypothesis H23 : getr R 23 = zw SHB.
  Hypothesis H18 : getr R 18 = zw ((S + 140) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 25 = zw hold.
  Hypothesis H21 : getr R 21 = zw bits.
  Hypothesis H20 : getr R 20 = zw bits.
  Hypothesis H24 : getr R 24 = zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HD : 0 < D.
  Hypothesis HDn : D + 4 * n <= 2 ^ 47.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 40.
  Hypothesis Hlb : 1 <= db <= 15.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hby : 0 <= byte < 256.
  Hypothesis Hix : BITSv (hold + byte * 2 ^ bits) db < n.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= nx < P + L.
  Hypothesis Hnx0 : 0 < nx.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DND : NF + 40 <= D \/ D + 4 * n <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 504 <= NF + 32.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504.
  Hypothesis AmN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng D (4 * n).
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZD : shz0 s6a_segs M D (4 * n).
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : cell s6a_segs M nx 1 byte.
  Hypothesis C240 : cell s6a_segs M (FA + 240) 8 (S + 128).
  Hypothesis C184 : cell s6a_segs M (FA + 184) 8 (S + 140).
  Hypothesis C128S : cell s6a_segs M (S + 128) 8 D.
  Hypothesis C140 : cell s6a_segs M (S + 140) 4 db.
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
  Local Ltac p1_sep I :=
    lazymatch goal with
    | |- ?x / 2 ^ 3 + 2147450881 <= NF + 32 \/ NF + 32 + 8 <= ?x / 2 ^ 3 + 2147450880 =>
        first [ apply (sh_apart_sub P L NF 64 x (NF + 32) (NF + 32 + 8) AmP AmN);
                  first [ (clear - Hx HNF HP HL HPL; lia) | lia ]
              | apply (sh_apart_sub D (4 * n) NF 64 x (NF + 32) (NF + 32 + 8) AmD AmN);
                  first [ (clear - I HD HDn HNF; lia) | lia ]
              | apply (sh_apart_sub S 7176 NF 64 x (NF + 32) (NF + 32 + 8) AmS AmN);
                  first [ (clear - HS HNF; lia) | lia ] ]
    | |- ?x / 2 ^ 3 + 2147450880 + 1 <= NF + 32 \/ NF + 32 + 8 <= ?x / 2 ^ 3 + 2147450880 =>
        replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia;
        first [ apply (sh_apart_sub S 7176 NF 64 x (NF + 32) (NF + 32 + 8) AmS AmN);
                  first [ (clear - HS HNF; lia) | lia ]
              | apply (sh_apart_sub D (4 * n) NF 64 x (NF + 32) (NF + 32 + 8) AmD AmN);
                  first [ (clear - I HD HDn HNF; lia) | lia ]
              | apply (sh_apart_sub P L NF 64 x (NF + 32) (NF + 32 + 8) AmP AmN);
                  first [ (clear - Hx HNF HP HL HPL; lia) | lia ] ]
    | |- _ <= NF + 32 \/ NF + 32 + 8 <= _ =>
        unfold lhd in DPN, DNS, DND, DNF;
        clear - DPN DNS DND DNF Hx Hix I HDn HNF HD HFA HS HP HL; lia
    | |- 0 <= _ /\ _ <= 2 ^ 64 =>
        first [ (clear - I Hix HD HDn; split; lia)
              | (clear - I Hix HD HDn; Z.div_mod_to_equations; split; lia) ]
    end.

  Definition dp_mem : word -> option BvBase.byte := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (nx + 1)).

  (** the pull's two outcomes as their own lemmas (a hit, a miss), so that no Qed holds four walks *)
  Lemma ds_pull_hitP : code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)) <= bits + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_P) M s6a_rom) (mkst R' (zw dist_B) dp_mem s6a_rom)
      /\ getr R' 25 = zw (hold + byte * 2 ^ bits) /\ getr R' 21 = zw (bits + 8) /\ getr R' 24 = zw (have - 1)
      /\ getr R' 10 = zw (here32 (tab (BITSv (hold + byte * 2 ^ bits) db)))
      /\ getr R' 26 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)))
      /\ getr R' 19 = zw (here32 (tab (BITSv (hold + byte * 2 ^ bits) db)) / 2 ^ 8)
      /\ getr R' 22 = zw ((S + 128) / 2 ^ 3 + 2147450880)
      /\ getr R' 20 = zw (bits + 8)
      /\ (forall q, reg_in q [10; 11; 12; 13; 19; 20; 21; 22; 24; 25; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H17 H28 H23 H18 H25 H21 H20 H24 HFA HNF HS HD HDn Hh Hb Hlb Hhv Hby Hix HP HL HPL Hx Hnx0
              DPN DNS DND DNF AmF AmN AmS AmD AmP ZS ZD Zp Cnx Cby C240 C184 C128S C140 TAB WN
              Rf Rs Rsh RD RDsh Rn Rp Rpsh.
    intros Ht.
    pose proof (BITSv_bound (hold + byte * 2 ^ bits) db ltac:(lia)) as Bi.
    pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ bits) db))) as Rb.
    pose proof (code_val_range (tab (BITSv (hold + byte * 2 ^ bits) db))) as Rcv.
    pose proof (Z.mod_pos_bound (tab (BITSv (hold + byte * 2 ^ bits) db)) (2 ^ 16) ltac:(lia)) as Rlo.
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
    assert (Bm : 0 <= byte * 2 ^ bits <= 255 * 2 ^ 40)
      by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg; lia]).
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; lia).
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by lia.
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
    assert (B128 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B140 : 0 <= (S + 140) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range nx ltac:(lia)) as Rx.
    rewrite shadow_of_div in Rx.
    unfold SHB in H23, Rx.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DND; hide DNF; unfold dist_P; symex_pc_lit.
    unfold dist_B, dist_H, dp_mem, here32.
    destruct (sh_byte s6a_segs M P L nx Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs dsP_C 80%nat [false; false; false; false; true; true; false; false; false; false; true]
        [RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
         RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (17, EVar 33%nat); (28, ELit 2); (18, EVar 34%nat);
         (25, EVar 35%nat); (21, EVar 36%nat); (20, EVar 36%nat); (24, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
         (38%nat, 2^47); (39%nat, 256); (40%nat, 2^60); (41%nat, 16); (42%nat, 2^60); (43%nat, 2^60);
         (44%nat, 2^16); (45%nat, 2^16)]
        NoRegions [FA; NF + 32; (S + 140) / 2 ^ 3 + 2147450880; hold; bits; have; nx; byte; S + 140; db; S + 128; D;
                   code_val (tab (BITSv (hold + byte * 2 ^ bits) db));
                   tab (BITSv (hold + byte * 2 ^ bits) db) mod 2 ^ 16]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1e34))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_e. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
      5: sfo_sok_e. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r.
      4: sfo_fb.
      3: sfo_vb_e. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto.
      2: sfo_pins.
      1: sfo_sc_e. 34: symex_auto. 33: symex_auto. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
      all: try exact Rk.
      all: try idx.
      all: try (p1_sep Bi).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try (lazymatch goal with |- acc_in _ _ => fail | |- _ => side end).
      all: try (ls_side TAB).
      all: try (idx; symexF_acc).
      all: try (rewrite here32_bits; lia).
      all: try null_ok.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-P0H" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (25%bv : reg)|]. split; [regv HR (21%bv : reg)|]. split; [regv HR (24%bv : reg)|].
      split; [regv HR (10%bv : reg)|].
      split; [let Q := fresh "Q" in symex_reg HR (26%bv : reg) as Q; rewrite Q; f_equal;
              first [apply here32_bits | idx; rewrite ?here32_bits; lia]|].
      split; [regv HR (19%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (20%bv : reg)|].
      fr_done Hfr.
    - pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs dsP_C 80%nat [false; false; true; true; false; true; true; false; false; false; false; true]
        [RVal (EVar 38%nat); RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
         RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (17, EVar 33%nat); (28, ELit 2); (18, EVar 34%nat);
         (25, EVar 35%nat); (21, EVar 36%nat); (20, EVar 36%nat); (24, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
         (38%nat, 2^47); (39%nat, 256); (40%nat, 2^60); (41%nat, 16); (42%nat, 2^60); (43%nat, 2^60);
         (44%nat, 2^16); (45%nat, 2^16); (46%nat, 8)]
        NoRegions [FA; NF + 32; (S + 140) / 2 ^ 3 + 2147450880; hold; bits; have; nx; byte; S + 140; db; S + 128; D;
                   code_val (tab (BITSv (hold + byte * 2 ^ bits) db));
                   tab (BITSv (hold + byte * 2 ^ bits) db) mod 2 ^ 16; k]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1e34))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_e. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
      5: sfo_sok_e. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r.
      4: sfo_fb.
      3: sfo_vb_e. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto.
      2: sfo_pins.
      1: sfo_sc_e. 35: symex_auto. 34: symex_auto. 33: symex_auto. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
      all: try exact Rk.
      all: try idx.
      all: try (p1_sep Bi).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try (lazymatch goal with |- acc_in _ _ => fail | |- _ => side end).
      all: try (ls_side TAB).
      all: try (idx; symexF_acc).
      all: try (rewrite here32_bits; lia).
      all: try null_ok.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-P1H" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (25%bv : reg)|]. split; [regv HR (21%bv : reg)|]. split; [regv HR (24%bv : reg)|].
      split; [regv HR (10%bv : reg)|].
      split; [let Q := fresh "Q" in symex_reg HR (26%bv : reg) as Q; rewrite Q; f_equal;
              first [apply here32_bits | idx; rewrite ?here32_bits; lia]|].
      split; [regv HR (19%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (20%bv : reg)|].
      fr_done Hfr.
  Qed.

  (** the pull's two outcomes as their own lemmas (a hit, a miss), so that no Qed holds four walks *)
  Lemma ds_pull_missP : bits + 8 < code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_P) M s6a_rom) (mkst R' (zw dist_H) dp_mem s6a_rom)
      /\ getr R' 25 = zw (hold + byte * 2 ^ bits) /\ getr R' 21 = zw (bits + 8) /\ getr R' 24 = zw (have - 1)
      /\ getr R' 10 = zw (here32 (tab (BITSv (hold + byte * 2 ^ bits) db)))
      /\ getr R' 26 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)))
      /\ getr R' 19 = zw (here32 (tab (BITSv (hold + byte * 2 ^ bits) db)) / 2 ^ 8)
      /\ getr R' 22 = zw ((S + 128) / 2 ^ 3 + 2147450880)
      /\ getr R' 20 = zw (bits + 8)
      /\ (forall q, reg_in q [10; 11; 12; 13; 19; 20; 21; 22; 24; 25; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H17 H28 H23 H18 H25 H21 H20 H24 HFA HNF HS HD HDn Hh Hb Hlb Hhv Hby Hix HP HL HPL Hx Hnx0
              DPN DNS DND DNF AmF AmN AmS AmD AmP ZS ZD Zp Cnx Cby C240 C184 C128S C140 TAB WN
              Rf Rs Rsh RD RDsh Rn Rp Rpsh.
    intros Ht.
    pose proof (BITSv_bound (hold + byte * 2 ^ bits) db ltac:(lia)) as Bi.
    pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ bits) db))) as Rb.
    pose proof (code_val_range (tab (BITSv (hold + byte * 2 ^ bits) db))) as Rcv.
    pose proof (Z.mod_pos_bound (tab (BITSv (hold + byte * 2 ^ bits) db)) (2 ^ 16) ltac:(lia)) as Rlo.
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
    assert (Bm : 0 <= byte * 2 ^ bits <= 255 * 2 ^ 40)
      by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg; lia]).
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; lia).
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by lia.
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
    assert (B128 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B140 : 0 <= (S + 140) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (shadow_of_range nx ltac:(lia)) as Rx.
    rewrite shadow_of_div in Rx.
    unfold SHB in H23, Rx.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DND; hide DNF; unfold dist_P; symex_pc_lit.
    unfold dist_B, dist_H, dp_mem, here32.
    destruct (sh_byte s6a_segs M P L nx Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF_open s6a_segs dsP_C 80%nat [false; false; false; false; true; true; false; false; false; false; false]
        [RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
         RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (17, EVar 33%nat); (28, ELit 2); (18, EVar 34%nat);
         (25, EVar 35%nat); (21, EVar 36%nat); (20, EVar 36%nat); (24, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
         (38%nat, 2^47); (39%nat, 256); (40%nat, 2^60); (41%nat, 16); (42%nat, 2^60); (43%nat, 2^60);
         (44%nat, 2^16); (45%nat, 2^16)]
        NoRegions [FA; NF + 32; (S + 140) / 2 ^ 3 + 2147450880; hold; bits; have; nx; byte; S + 140; db; S + 128; D;
                   code_val (tab (BITSv (hold + byte * 2 ^ bits) db));
                   tab (BITSv (hold + byte * 2 ^ bits) db) mod 2 ^ 16]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1e34))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_e. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
      5: sfo_sok_e. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r.
      4: sfo_fb.
      3: sfo_vb_e. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto.
      2: sfo_pins.
      1: sfo_sc_e. 34: symex_auto. 33: symex_auto. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
      all: try exact Rk.
      all: try idx.
      all: try (p1_sep Bi).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try (lazymatch goal with |- acc_in _ _ => fail | |- _ => side end).
      all: try (ls_side TAB).
      all: try (idx; symexF_acc).
      all: try (rewrite here32_bits; lia).
      all: try null_ok.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-P0M" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (25%bv : reg)|]. split; [regv HR (21%bv : reg)|]. split; [regv HR (24%bv : reg)|].
      split; [regv HR (10%bv : reg)|].
      split; [let Q := fresh "Q" in symex_reg HR (26%bv : reg) as Q; rewrite Q; f_equal;
              first [apply here32_bits | idx; rewrite ?here32_bits; lia]|].
      split; [regv HR (19%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (20%bv : reg)|].
      fr_done Hfr.
    - pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs dsP_C 80%nat [false; false; true; true; false; true; true; false; false; false; false; false]
        [RVal (EVar 38%nat); RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
         RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (17, EVar 33%nat); (28, ELit 2); (18, EVar 34%nat);
         (25, EVar 35%nat); (21, EVar 36%nat); (20, EVar 36%nat); (24, EVar 37%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
         (38%nat, 2^47); (39%nat, 256); (40%nat, 2^60); (41%nat, 16); (42%nat, 2^60); (43%nat, 2^60);
         (44%nat, 2^16); (45%nat, 2^16); (46%nat, 8)]
        NoRegions [FA; NF + 32; (S + 140) / 2 ^ 3 + 2147450880; hold; bits; have; nx; byte; S + 140; db; S + 128; D;
                   code_val (tab (BITSv (hold + byte * 2 ^ bits) db));
                   tab (BITSv (hold + byte * 2 ^ bits) db) mod 2 ^ 16; k]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1e34))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_e. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
      5: sfo_sok_e. 16: sfo_sok_r. 15: sfo_sok_r. 14: sfo_sok_r. 13: sfo_sok_r. 12: sfo_sok_r. 11: sfo_sok_r. 10: sfo_sok_r. 9: sfo_sok_r. 8: sfo_sok_r. 7: sfo_sok_r. 6: sfo_sok_r. 5: sfo_sok_r.
      4: sfo_fb.
      3: sfo_vb_e. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto.
      2: sfo_pins.
      1: sfo_sc_e. 35: symex_auto. 34: symex_auto. 33: symex_auto. 32: symex_auto. 31: symex_auto. 30: symex_auto. 29: symex_auto. 28: symex_auto. 27: symex_auto. 26: symex_auto. 25: symex_auto. 24: symex_auto. 23: symex_auto. 22: symex_auto. 21: symex_auto. 20: symex_auto. 19: symex_auto. 18: symex_auto. 17: symex_auto. 16: symex_auto. 15: symex_auto. 14: symex_auto. 13: symex_auto. 12: symex_auto. 11: symex_auto. 10: symex_auto. 9: symex_auto. 8: symex_auto. 7: symex_auto. 6: symex_auto. 5: symex_auto. 4: symex_auto. 3: symex_auto. 2: symex_auto. 1: symex_auto.
      all: try exact Rk.
      all: try idx.
      all: try (p1_sep Bi).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try (lazymatch goal with |- acc_in _ _ => fail | |- _ => side end).
      all: try (ls_side TAB).
      all: try (idx; symexF_acc).
      all: try (rewrite here32_bits; lia).
      all: try null_ok.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-P1M" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (25%bv : reg)|]. split; [regv HR (21%bv : reg)|]. split; [regv HR (24%bv : reg)|].
      split; [regv HR (10%bv : reg)|].
      split; [let Q := fresh "Q" in symex_reg HR (26%bv : reg) as Q; rewrite Q; f_equal;
              first [apply here32_bits | idx; rewrite ?here32_bits; lia]|].
      split; [regv HR (19%bv : reg)|]. split; [regv HR (22%bv : reg)|]. split; [regv HR (20%bv : reg)|].
      fr_done Hfr.
  Qed.

  (** one trip of the pull, then the entry lookup again (+ 0x1d88): dist_B on a hit, dist_H on a miss *)
  Lemma ds_pull : forall hit : bool,
    (if hit then code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)) <= bits + 8
     else bits + 8 < code_bits (tab (BITSv (hold + byte * 2 ^ bits) db))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_P) M s6a_rom)
                  (mkst R' (zw (if hit then dist_B else dist_H)) dp_mem s6a_rom)
      /\ getr R' 25 = zw (hold + byte * 2 ^ bits) /\ getr R' 21 = zw (bits + 8) /\ getr R' 24 = zw (have - 1)
      /\ getr R' 10 = zw (here32 (tab (BITSv (hold + byte * 2 ^ bits) db)))
      /\ getr R' 26 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)))
      /\ getr R' 19 = zw (here32 (tab (BITSv (hold + byte * 2 ^ bits) db)) / 2 ^ 8)
      /\ getr R' 22 = zw ((S + 128) / 2 ^ 3 + 2147450880)
      /\ getr R' 20 = zw (bits + 8)
      /\ (forall q, reg_in q [10; 11; 12; 13; 19; 20; 21; 22; 24; 25; 26]%bv = false -> getr R' q = getr R q).
  Proof using H9 H17 H28 H23 H18 H25 H21 H20 H24 HFA HNF HS HD HDn Hh Hb Hlb Hhv Hby Hix HP HL HPL Hx Hnx0
              DPN DNS DND DNF AmF AmN AmS AmD AmP ZS ZD Zp Cnx Cby C240 C184 C128S C140 TAB WN
              Rf Rs Rsh RD RDsh Rn Rp Rpsh.
    intros hit Ht. destruct hit; [exact (ds_pull_hitP Ht) | exact (ds_pull_missP Ht)].
  Qed.
End Pull.
End FXG.
