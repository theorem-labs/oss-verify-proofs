(* ZIB_A, arm group LEN (g-residue,           ): one trip of the distance code's first-level loop with input left on the
   dsl ASan image (derived from IbA_LenSym1b by                      ), in the footprint form: from the pull dist_P
   (the loop head dist_H with have != 0, or in()'s return with bytes), one byte off next (next + 1 stored, the byte's
   shadow checked: 0, or a partial granule the byte lies in), &distbits / &distcode reloaded behind their shadow
   checks, hold += byte << the bits copy, the entry at BITS(distbits) and its bits byte, have - 1, the copy and bits
   + 8; the test: bits >= here.bits goes to here (dist_B), else back to the loop head.
   zlib 1.4 (G, subagent of           ,           ; read off                                 , paths by
                         from b06ec: FTFFF / FTFFT and, for a partial granule, TTTFFF / TTTFFT): dist_P = + 0x1bcc;
   35 / 34 / 37 / 36 steps, 11 loads on every path. The shadow base is s9; s3 / s10 hold the shadow addresses of
   &distcode / &distbits (since IbA_DistSym1a); hold is s11; the bits copy is s6 (`sll a1,a1,s6`, `add s6,s6,8`);
   here.bits goes to s8; &distbits is reloaded into a4 (frame 120). `bltu s6,s8` goes back to dist_H (miss), else
   `j` to dist_B (hit): NO reload of S + 144 on a hit at 1.4, so s6 = bits + 8 on both and the frame cell FA + 376 is
   not read. The vectors are the 1.3.1 ones. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_LenFast2a IbA_DistSym1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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
      apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); lia
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q;
  first [reflexivity | idx; f_equal; rewrite ?szwrap32_small, ?szwrap64_small, ?zalu_sll_small by nia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition dist_P : Z := (addr! (AddrA.f_inflateBack + 0x1bcc)).   (* the pull, have != 0; 1.3.1: + 0x1c10 *)
Definition dsP_C : cfg := CFG [] [] [] [dist_B; dist_H] [].

Section Pull.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA NF S D n hold bits have nx byte db P L : Z)
            (tab : Z -> Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H19 : getr R 19 = zw ((S + 128) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 26 = zw ((S + 140) / 2 ^ 3 + 2147450880).
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis H20 : getr R 22 = zw bits.
  Hypothesis H21 : getr R 21 = zw have.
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
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis DND : NF + 40 <= D \/ D + 4 * n <= NF + 32.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 472 <= NF + 32.
  Hypothesis AmF : LayoutA.amem_rng FA 472.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmD : LayoutA.amem_rng D (4 * n).
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis ZD : shz0 s6a_segs M D (4 * n).
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis Cby : cell s6a_segs M nx 1 byte.
  Hypothesis C168 : cell s6a_segs M (FA + 168) 8 (S + 128).
  Hypothesis C112 : cell s6a_segs M (FA + 120) 8 (S + 140).
  Hypothesis C112S : cell s6a_segs M (S + 128) 8 D.
  Hypothesis C124 : cell s6a_segs M (S + 140) 4 db.
  Hypothesis TAB : cells s6a_segs M D 4 4 n tab.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis RD : rng RNG D (4 * n).
  Hypothesis RDsh : rng RNG (D / 2 ^ 3 + 2147450880) ((D + 4 * n - 1) / 2 ^ 3 - D / 2 ^ 3 + 1).
  Hypothesis Rn : rng RNG (NF + 32) 8.
  Hypothesis Rp : rng RNG P L.
  Hypothesis Rpsh : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (BITSv_bound (hold + byte * 2 ^ bits) db ltac:(lia)) as Bi;
    pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ bits) db))) as Rb;
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia);
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia);
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia);
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia;
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia;
    assert (B104 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (B120 : 0 <= (S + 140) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    pose proof (shadow_of_range nx ltac:(lia)) as Rx; rewrite shadow_of_div in Rx;
    unfold SHB in H24, Rx;
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DND; hide DNF;
    unfold dist_P; symex_pc_lit.

  (* A08 speed kit step 7 (            ): ds_pull's post-walk separation goals (`_ <= NF + 32 \/ NF + 32 + 8 <= _`: the 8-byte
     store at next against every later load), closed from the right pair of facts instead of sh_sep's / side's tries over
     the whole context; under `try`, a goal it does not close stays for the 11-15 sweeps. *)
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

  (** the trip's test, as one disjunction: the run stops at dist_B (hit) or dist_H (miss) *)
  Lemma ds_pull : forall hit : bool,
    (if hit then code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)) <= bits + 8
     else bits + 8 < code_bits (tab (BITSv (hold + byte * 2 ^ bits) db))) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw dist_P) M s6a_rom)
                  (mkst R' (zw (if hit then dist_B else dist_H)) dp_mem s6a_rom)
      /\ getr R' 27 = zw (hold + byte * 2 ^ bits) /\ getr R' 18 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
      /\ getr R' 10 = zw (D + 4 * BITSv (hold + byte * 2 ^ bits) db)
      /\ getr R' 24 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)))
      /\ getr R' 22 = zw (bits + 8)
      /\ (forall q, reg_in q [10; 11; 12; 14; 18; 21; 22; 24; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H23 H24 H19 H25 H26 H18 H20 H21 HFA HNF HS HD HDn Hh Hb Hlb Hhv Hby Hix HP HL HPL Hx DPN DNS DND DNF
              AmF AmN AmS AmD AmP ZS ZD Zp Cnx Cby C168 C112 C112S C124 TAB WN Rf Rs Rsh RD RDsh Rn Rp Rpsh.
    intros hit Ht. pose proof (BITSv_bound (hold + byte * 2 ^ bits) db ltac:(lia)) as Bi. 
    pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ bits) db))) as Rb. 
    assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia). 
    assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia). 
    assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia). 
    assert (Hh2 : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia. 
    assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia. 
    assert (B104 : 0 <= (S + 128) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). 
    assert (B120 : 0 <= (S + 140) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). 
    pose proof (shadow_of_range nx ltac:(lia)) as Rx. 
    rewrite shadow_of_div in Rx. 
    unfold SHB in H24, Rx. 
    let hide H := (let T := type of H in change (lhd T) in H) in hide DPN; hide DNS; hide DND; hide DNF; unfold dist_P; symex_pc_lit.
    unfold dist_B, dist_H, dp_mem.
    destruct (sh_byte s6a_segs M P L nx Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0]; destruct hit.
    - symexF_open s6a_segs dsP_C 60%nat [false; true; false; false; false]
        [RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0);
         RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (23, EVar 33%nat); (25, ELit 2147450880); (19, EVar 34%nat); (26, EVar 35%nat);
         (27, EVar 36%nat); (18, EVar 37%nat); (22, EVar 37%nat); (21, EVar 38%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^40); (37%nat, 41);
         (38%nat, 2^31); (39%nat, 2^47); (40%nat, 2^60); (41%nat, 256); (42%nat, 2^60); (43%nat, 2^60);
         (44%nat, 16); (45%nat, 256); (46%nat, 2^60)]
        NoRegions [FA; NF + 32; (S + 128) / 2 ^ 3 + 2147450880; (S + 140) / 2 ^ 3 + 2147450880; hold; bits; have;
                   nx; S + 140; byte; S + 128; D; db; code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)); 0]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1bcc))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try idx.
      all: try (p1_sep Bi).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try (lazymatch goal with |- acc_in _ _ => fail | |- _ => side end).
      all: try (ls_side TAB).
      all: try (idx; symexF_acc).
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LP0H" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (18%bv : reg)|]. split; [regv HR (21%bv : reg)|].
      split; [regv HR (10%bv : reg)|]. split; [regv HR (24%bv : reg)|]. split; [regv HR (22%bv : reg)|].
      fr_done Hfr.
    - symexF_open s6a_segs dsP_C 60%nat [false; true; false; false; true]
        [RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0);
         RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (23, EVar 33%nat); (25, ELit 2147450880); (19, EVar 34%nat); (26, EVar 35%nat);
         (27, EVar 36%nat); (18, EVar 37%nat); (22, EVar 37%nat); (21, EVar 38%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^40); (37%nat, 41);
         (38%nat, 2^31); (39%nat, 2^47); (40%nat, 2^60); (41%nat, 256); (42%nat, 2^60); (43%nat, 2^60);
         (44%nat, 16); (45%nat, 256)]
        NoRegions [FA; NF + 32; (S + 128) / 2 ^ 3 + 2147450880; (S + 140) / 2 ^ 3 + 2147450880; hold; bits; have;
                   nx; S + 140; byte; S + 128; D; db; code_bits (tab (BITSv (hold + byte * 2 ^ bits) db))]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1bcc))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try idx.
      all: try (p1_sep Bi).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try (lazymatch goal with |- acc_in _ _ => fail | |- _ => side end).
      all: try (ls_side TAB).
      all: try (idx; symexF_acc).
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LP0M" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (18%bv : reg)|]. split; [regv HR (21%bv : reg)|].
      split; [regv HR (10%bv : reg)|]. split; [regv HR (24%bv : reg)|]. split; [regv HR (22%bv : reg)|].
      fr_done Hfr.
    - pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs dsP_C 60%nat [true; true; true; false; false; false]
        [RVal (EVar 39%nat); RVal (EVar 47%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat);
         RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0);
         RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (23, EVar 33%nat); (25, ELit 2147450880); (19, EVar 34%nat); (26, EVar 35%nat);
         (27, EVar 36%nat); (18, EVar 37%nat); (22, EVar 37%nat); (21, EVar 38%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^40); (37%nat, 41);
         (38%nat, 2^31); (39%nat, 2^47); (40%nat, 2^60); (41%nat, 256); (42%nat, 2^60); (43%nat, 2^60);
         (44%nat, 16); (45%nat, 256); (46%nat, 2^60); (47%nat, 8)]
        NoRegions [FA; NF + 32; (S + 128) / 2 ^ 3 + 2147450880; (S + 140) / 2 ^ 3 + 2147450880; hold; bits; have;
                   nx; S + 140; byte; S + 128; D; db; code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)); 0;
                   k]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1bcc))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try idx.
      all: try (p1_sep Bi).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try (lazymatch goal with |- acc_in _ _ => fail | |- _ => side end).
      all: try (ls_side TAB).
      all: try (idx; symexF_acc).
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LP1H" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (18%bv : reg)|]. split; [regv HR (21%bv : reg)|].
      split; [regv HR (10%bv : reg)|]. split; [regv HR (24%bv : reg)|]. split; [regv HR (22%bv : reg)|].
      fr_done Hfr.
    - pose proof (addr_slow1 nx k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF_open s6a_segs dsP_C 60%nat [true; true; true; false; false; true]
        [RVal (EVar 39%nat); RVal (EVar 47%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat);
         RVal (ELit 0); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0);
         RVal (EVar 45%nat)]
        [(9, EVar 32%nat); (23, EVar 33%nat); (25, ELit 2147450880); (19, EVar 34%nat); (26, EVar 35%nat);
         (27, EVar 36%nat); (18, EVar 37%nat); (22, EVar 37%nat); (21, EVar 38%nat)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^40); (37%nat, 41);
         (38%nat, 2^31); (39%nat, 2^47); (40%nat, 2^60); (41%nat, 256); (42%nat, 2^60); (43%nat, 2^60);
         (44%nat, 16); (45%nat, 256); (46%nat, 2^60); (47%nat, 8)]
        NoRegions [FA; NF + 32; (S + 128) / 2 ^ 3 + 2147450880; (S + 140) / 2 ^ 3 + 2147450880; hold; bits; have;
                   nx; S + 140; byte; S + 128; D; db; code_bits (tab (BITSv (hold + byte * 2 ^ bits) db)); 0;
                   k]
        NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1bcc))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: try exact Rk.
      all: try idx.
      all: try (p1_sep Bi).
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try (lazymatch goal with |- acc_in _ _ => fail | |- _ => side end).
      all: try (ls_side TAB).
      all: try (idx; symexF_acc).
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LP1M" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (27%bv : reg)|]. split; [regv HR (18%bv : reg)|]. split; [regv HR (21%bv : reg)|].
      split; [regv HR (10%bv : reg)|]. split; [regv HR (24%bv : reg)|]. split; [regv HR (22%bv : reg)|].
      fr_done Hfr.
  Qed.
End Pull.
End FXG.
