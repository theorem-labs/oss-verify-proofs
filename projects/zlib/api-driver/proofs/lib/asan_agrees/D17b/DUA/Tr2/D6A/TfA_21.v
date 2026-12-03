(*                     (                    ): r2 port of         D17b/D6A/TfA_21.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows,      speed, proof structure only (About of every declaration compared with the plain build): a text-local lia that tries the unguarded relevance prune first (                    ); the runs' side closer as its own sentence after each run, its alternatives tried hits first (TfA_4's profile; the 11-15 list kept after them;                 ); statements and proofs otherwise as 11-15. *)
(*                        (helper under                     ,                   ):     speed edition 2 over         's
   edition 1 (        ), proof text only: lbodyA's four runs through a text-local OPEN copy of                   (its six
   side assertions closed by their own sentences, after            's sfo_split); fast access / shadow-read / side-goal
   picks by address base in front of the 11-15 hook and closer bodies (kept as their fallbacks); lbodyA's two bi_valid
   cases as the Section lemmas lbodyA_keep / lbodyA_flush (lbodyA's statement unchanged, it dispatches). The ten
   declarations of edition 1 keep their statements word for word. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 21: the bl_order loop of
   send_all_trees (D6U/TFB6u_7's hiter / hloop in the FI form): one rank's body (+0x1218 -> +0x1300: bl_order[rank]
   behind its shadow check, whose byte is 3 in the last granule of the 19-byte table so the slow path's compare runs,
   bl_tree[bl_order[rank]].Len, send_bits(Len, 3) keep or flush), the step (+0x1300 -> +0x1218 | +0x136c), and the
   loop by induction on the ranks left. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel RefFlushBlk9.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_3 TfA_1w TfA_17 TfA_19 TfA_20 TrAlign6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1 TFB6u_3 CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ =>
  Ltac2.Std.clear (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* a shadow byte by sh_rd, a tree entry through the function environment, else BtTac6a's (cells / cell) *)
Ltac tf_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              lazymatch v with
              | pb ?tt ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
                    eapply (CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | arr_get bl_order_a ?i =>
                  match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
                    eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H);
                      [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
(*     (           ): a shadow read `x / 2 ^ 3 + SHB` = 0 from the shz0 fact whose base occurs in x (one lia instead of
   one per shz0 fact); otherwise tf_read_hook as before *)
Local Ltac tf_sh_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      match goal with
      | H : shz0 segs m ?P ?len |- _ => lazymatch x with context [P] => apply (sh0_rd segs m P len x H); lia end
      end
  end.
Local Ltac tf_read_hook2 := first [ tf_sh_rd | tf_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook2.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 112).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
(*     (           ): fast access picks, tried before the 11-15 hook body (kept below as the fallback).
   A shadow byte `zw (x / 2 ^ 3 + c)`: the shadow rng fact `rng RNG (P / 2 ^ 3 + c) ((Q - 1) / 2 ^ 3 - _ / 2 ^ 3 + 1)`
   whose base P occurs in x, P <= x <= Q - 1 by lia, the two quotient bounds by Z.div_le_mono, then lia over those two
   only; or a numeral rng fact (the tables' shadow), x's range by lia, then the division lia over that one fact.
   A plain address: the rng fact whose base occurs in the address. *)
Local Ltac tf_is_num z := lazymatch z with Zpos _ => idtac | Z0 => idtac end.
Local Ltac tf_acc_sh :=
  lazymatch goal with
  | |- acc_in _ (zw (?x / 2 ^ 3 + ?c), _) =>
      first [ match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ((?Q - 1) / 2 ^ 3 - _ / 2 ^ 3 + 1) |- _ =>
                  lazymatch x with context [P] =>
                    let H1 := fresh "Hx" in assert (H1 : P <= x <= Q - 1) by lia;
                    eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | ];
                    let D1 := fresh "D" in let D2 := fresh "D" in
                    assert (D1 : P / 2 ^ 3 <= x / 2 ^ 3) by (apply Z.div_le_mono; [lia | exact (proj1 H1)]);
                    assert (D2 : x / 2 ^ 3 <= (Q - 1) / 2 ^ 3) by (apply Z.div_le_mono; [lia | exact (proj2 H1)]);
                    clear - D1 D2; lia
                  end
              end
            | match goal with
              | H : rng RNG ?lo ?n |- _ =>
                  tf_is_num lo; tf_is_num n; tf_is_num c;
                  let H1 := fresh "Hx" in assert (H1 : (lo - c) * 2 ^ 3 <= x < (lo + n - c) * 2 ^ 3) by lia;
                  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | clear - H1; Z.div_mod_to_equations; lia]
              end ]
  end.
Local Ltac tf_acc_pl :=
  lazymatch goal with
  | |- acc_in _ (zw ?a, _) =>
      match goal with H : rng RNG ?P _ |- _ => lazymatch a with context [P] => acc_by H end end
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ tf_acc_sh | tf_acc_pl |
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end ].

Local Ltac side_closer :=
  try solve [ intros; cbn [TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | cbn [TFB6u_1.tfF]; symex_read_auto
            | cbn [TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | sh_rd
            | sh_sep
            | symmetry; apply zw_u
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; lia | reflexivity ] end
            | symexF_acc ].

(*      (           , after            's                   ): text-local OPEN form of E1/SymEx2F.symexF, word for word
   except that its six side assertions are left open (first branch idtac) and closed by their own sentences `6: sfo_acc.
   5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word). *)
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
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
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

(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 strm, 38 data_type mod 2 ^ 32 *)
Definition dVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 32); (39%nat, 2 ^ 64)].
Definition KPA : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (20, EVar 34); (21, EVar 35); (23, ELit 2147450880);
   (8, EAdd (EVar 32) (ELit 5912)); (24, EAdd (EVar 32) (ELit 2047)); (19, EAdd (EVar 32) (ELit 2506));
   (2, EVar 36)].

Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
(*     (           ): side goals by shape first, each falling back to side_closer: a shadow / client separation by
   ShadowSym.sh_apart_sub(') over the amem_rng facts whose bases occur in the two addresses; a shadow-top bound
   `x / 2 ^ 3 + c <= 2 ^ 64` from x < 2 ^ 63 (lia) and Z.div_lt_upper_bound; a read goal straight to the read closer *)
Local Ltac tf_sep :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      match goal with
      | Ha : amem_rng ?a ?n |- _ =>
          lazymatch x with context [a] =>
            match goal with
            | Hb : amem_rng ?a' ?n' |- _ =>
                lazymatch b with context [a'] => apply (sh_apart_sub a n a' n' x b c Ha Hb); lia end
            end
          end
      end
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      match goal with
      | Ha : amem_rng ?a ?n |- _ =>
          lazymatch x with context [a] =>
            match goal with
            | Hb : amem_rng ?a' ?n' |- _ =>
                lazymatch b with context [a'] => apply (sh_apart_sub' a n a' n' x b c Ha Hb); lia end
            end
          end
      end
  end.
Local Ltac tf_shtop :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + ?c <= 2 ^ 64 =>
      let H1 := fresh "Hx" in assert (H1 : x < 2 ^ 63) by lia;
      let D := fresh "D" in assert (D : x / 2 ^ 3 < 2 ^ 60) by (apply Z.div_lt_upper_bound; lia);
      clear - D; lia
  end.
Local Ltac tf_side_fast :=
  first [ solve [ tf_sep ]
        | solve [ tf_shtop ]
        | lazymatch goal with
          | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => solve [ cbn [TFB6u_1.tfF]; symex_read_auto ]
          end ].
Local Ltac run_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- context [mstepsF _ _ _ _] => idtac
  | |- _ => first [ tf_side_fast | side_closer ]
  end.
(* open an FI memory: the state's cells and bounds, its zero shadow, the footprint's ranges *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let MF := fresh "MF" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & _ & MF & _); unfold mapped, TFB_FRAME6a, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in
  let BLd := fresh "BLd" in
  pose proof (arrays_fc s6a_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6a_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6a_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let HSZ := fresh "HSZ" in
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZ; unfold dsl_SIZE in HSZ;
  let HS8 := fresh "HS8" in pose proof (ubt_S8 _ _ (tfa_ub HH)) as HS8;
  let HAS := fresh "HAS" in let HASu := fresh "HASu" in
  pose proof (tfa_amS HH) as HAS; unfold dsl_SIZE in HAS; pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO in HASu;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HAF := fresh "HAF" in pose proof (tfa_amF HH) as HAF; unfold TFB_FRAME6a, BT_FRAME6a in HAF;
  let SH := fresh "SH" in pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as SH;
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH;
  let HRS := fresh "HRS" in pose proof (tfa_rS HH) as HRS; unfold dsl_SIZE in HRS;
  let HRSd := fresh "HRSd" in
  assert (HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rSs HH)]);
  let HRI := fresh "HRI" in pose proof (tfa_rI HH) as HRI.


Local Ltac br_fwdW HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdW HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Local Ltac rod_t2 HRC MS MP :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_t2 :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TfA_1w.G2; cbn [app];
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  apply agree_out_refl.
Local Ltac gr_t := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat apply wbytes_grows; exact Hx.

(* the run's end: FI over the forwarded state (its equation left as the one goal), the registers, the frame *)
Local Ltac d_fin HF0 HB HRC MS MP :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwdW HB M;
      lazymatch goal with
      | H1 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|];
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0);
                   [ eapply BR_eqst; [exact H1|] | rod_t2 HRC MS MP | ag_t2 | gr_t ]
                 | split; [try unfold TfA_19.DK; try unfold TfA_3.KR; bt_regs_of HR Hfr | bt_fr_weak Hfr] ]
      end
  end.

(* the send's equations: the new bi_buf (BitsModel2.nb_eqm2), its two bytes, the flushed carry, bi_valid *)
Local Ltac modeq :=
  lazymatch goal with
  | |- ?A mod 2 ^ 16 = ?B mod 2 ^ 16 =>
      first [ reflexivity | f_equal; lia | rewrite <- (Z.mod_add B 1 (2 ^ 16)) by lia; f_equal; lia ]
  end.
Local Ltac nbt := unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | modeq].


Local Ltac carry_t :=
  rewrite ?szwrap32_small by lia; apply carry_gen;
  [ first [ lia | apply Z.mod_pos_bound; lia
          | change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia ]
  | first [ rewrite Z.mod_small by lia; lia | modeq
          | change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; modeq ]
  | unfold Buf_size; lia
  | lia ].

Local Ltac seq_close :=
  first [ reflexivity
        | lia
        | nbt
        | apply TfA_17.as2; [lia | lia | apply byte0_eq; nbt | apply TrAlign6a.byte1_eqA; nbt]
        | carry_t
        | rewrite ?szwrap32_small by lia; unfold Buf_size; lia ].

Local Ltac open_bits HF0 Hsc :=
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  pose proof (dsl_pending _ _ _ _ _ _ _ _ Hsc) as C40; pose proof (dsl_pending_buf _ _ _ _ _ _ _ _ Hsc) as C16;
  pose proof (dsl_bi_buf _ _ _ _ _ _ _ _ Hsc) as C5936; pose proof (dsl_bi_valid _ _ _ _ _ _ _ _ Hsc) as C5940;
  let HSZP := fresh "HSZP" in pose proof (TfA_1.fi_shzP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF0) as HSZP;
  let HAP := fresh "HAP" in let HAPu := fresh "HAPu" in
  pose proof (tfa_amP HH) as HAP; pose proof HAP as HAPu; unfold amem_rng, SHB, HIGHMEM_LO in HAPu;
  let HRP := fresh "HRP" in let HPBL := fresh "HPBL" in pose proof (tfa_rP HH) as HRP; pose proof (tfa_pbl HH) as HPBL;
  let HRPd := fresh "HRPd" in
  assert (HRPd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
                   ((p_pending_buf p + PBL - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rPs HH)]).


Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_fi := (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_trans := (TfA_1w.fiw_trans F mem0 mem S p PBL sp L LB).
Local Abbreviation LR := (TfA_20.LR S sp last).

(* LR's registers; EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 PB, 38 pending, 39 bi_buf, 40 bi_valid,
   41 mb, 42 l_max_code, 43 d_max_code, 44 rank, 45 the bl_order granule's shadow byte *)
Definition LRP : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (23, ELit 2147450880); (8, EAdd (EVar 32) (ELit 5912));
   (24, EAdd (EVar 32) (ELit 2047)); (2, EVar 36); (22, EAdd (EVar 32) (ELit 5940));
   (16, EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)); (19, EVar 43); (12, EVar 42);
   (25, EVar 40); (5, ESub (EAdd (EVar 41) (ELit 1)) (EVar 44)); (28, EAdd (ELit AddrA.d_bl_order) (EVar 44));
   (14, EAdd (ELit AddrA.d_bl_order) (EVar 44)); (6, EAdd (EVar 32) (ELit 2750)); (10, EAdd (EVar 32) (ELit 5936));
   (11, EAdd (EVar 32) (ELit 16)); (13, EAdd (EVar 32) (ELit 40)); (7, ELit 14); (21, ELit 16);
   (29, EAdd (EShr (EAdd (EVar 32) (ELit 5936)) 3) (ELit 2147450880));
   (31, EAdd (EShr (EAdd (EVar 32) (ELit 16)) 3) (ELit 2147450880));
   (20, EAdd (EShr (EAdd (EVar 32) (ELit 40)) 3) (ELit 2147450880))].
Definition lVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 63); (39%nat, 65536); (40%nat, 17); (41%nat, 19); (42%nat, 573); (43%nat, 61); (44%nat, 19);
   (45%nat, 8)].
Definition lbC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat] [(addr! (AddrA.f__tr_flush_block + 0x1300))] [].
Definition lsC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrA.f__tr_flush_block + 0x1218)); (addr! (AddrA.f__tr_flush_block + 0x136c))] [].

Local Ltac runl C fuel dirs rds pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in LRP in
  let vbv := eval vm_compute in lVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
(* runl with the OPEN engine: six side goals left, closed by `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins.
   1: sfo_sc.` *)
Local Ltac runl_o C fuel dirs rds pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in LRP in
  let vbv := eval vm_compute in lVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac lrd H :=
  destruct H as (L8 & L9 & L23 & L18 & L24 & L2 & L22 & L16 & L19 & L12 & L25 & L5 & L28 & L14 & L6 & L10 & L11
                 & L13 & L7 & L21 & L29 & L31 & L20).

(* +0x1218: one rank: send_bits(bl_tree[bl_order[r]].Len, 3) *)
(*     (           ): lbodyA's two bi_valid cases as Section lemmas (its single Qed was 2.4 s u); lbodyA keeps its
   statement and dispatches by the same case split *)
Lemma lbodyA_keep : forall regs m1 m X mb lm dm r, ds_bi_valid X <= 13 ->
  FI m1 m X -> LR regs mb lm dm r X -> 3 <= mb <= 18 -> 0 <= r <= mb -> 0 <= bufp < 2 ^ 64 -> BINV PBL X ->
  sb_room PBL X 3 -> (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X) c < 16) ->
  0 <= lm < 573 -> 0 <= dm < 60 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1218)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x1300)) : word) m' s6a_rom)
    /\ FIW m1 m m' (send_bits X (Len X TB (arr_get bl_order_a r)) 3)
    /\ LR R mb lm dm r (send_bits X (Len X TB (arr_get bl_order_a r)) 3)
    /\ (forall q : reg, reg_in q [1; 15; 25; 26; 27]%bv = false -> getr R q = getr regs q).
Proof.
  intros regs m1 m X mb lm dm r A1 HF HL Hmb Hr Hbufp HBI Hroom Hbl Hl Hd. pose proof HF as HF0. open_fi HF. lrd HL.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HBI as (Hbv & Hbb & Hpend). open_bits HF0 Hsc. unfold TfA_20.LR, sb_room in *.
  pose proof (bl_order_cellsA s6a_segs m trodA_ok6a HRC) as BO. cbn [tr_bl_order R6a] in BO.
  pose proof (bl_order_bound r) as Bor.
  assert (Btf : 0 <= TFB6u_1.tfF X 5 r < 19) by (cbn [TFB6u_1.tfF]; exact Bor).
  (* the tables' shadow (TreesApiF6a.TAB_SH_LO / TAB_SH_HI), its bounds computed to literals from AddrA *)
  pose proof (tfa_rT HH) as HRT'.
  let lo := eval vm_compute in TAB_SH_LO in let n := eval vm_compute in (TAB_SH_HI - TAB_SH_LO) in
  change (rng RNG lo n) in HRT'.
  pose proof (Hbl (arr_get bl_order_a r) ltac:(lia)) as Vc.
  assert (Ev : pb (ds_bl_tree_dl X) (arr_get bl_order_a r) = arr_get (ds_bl_tree_dl X) (arr_get bl_order_a r))
    by (apply CompressBlk6u_1.pb_small; lia).
  pose proof (TfA_1.fi_tab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF0) as HTAB.
  destruct HTAB as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HTBO & _).
  destruct (sh_byte s6a_segs m AddrA.d_bl_order 19 (r + AddrA.d_bl_order) HTBO ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(lia)) as (k & Hk8 & Hok & Hrk).
  unfold Len. cbn [tree_dl].
  pose proof (sb_nb_range X (arr_get (ds_bl_tree_dl X) (arr_get bl_order_a r))) as Hnb.
  assert (Ebv : ds_bi_valid (send_bits X (arr_get (ds_bl_tree_dl X) (arr_get bl_order_a r)) 3) = ds_bi_valid X + 3)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_keep_eq by (unfold Buf_size; lia).
    destruct (Z.eq_dec k 0) as [K0|K0].
    + subst k.
      runl_o lbC 60%nat [false; false; false; true; false]
        [RVal (EVar 45); RVal (EApp1 5 (EVar 44)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 4 (EApp1 5 (EVar 44)));
         RVal (EVar 39); RVal (ELit 0)]
        [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm; r; 0] X.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: run_post.
      d_fin HF0 HB HRC MS MP. cbn [TFB6u_1.tfF]. rewrite ?Ev. st_eq; seq_close.
    + pose proof (addr_slow1 (r + AddrA.d_bl_order) k ltac:(lia) Hok K0) as (Hsl0 & Hsl).
      runl_o lbC 60%nat [true; true; false; false; true; false]
        [RVal (EVar 45); RVal (EApp1 5 (EVar 44)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 4 (EApp1 5 (EVar 44)));
         RVal (EVar 39); RVal (ELit 0)]
        [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm; r; k] X.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: run_post.
      d_fin HF0 HB HRC MS MP. cbn [TFB6u_1.tfF]. rewrite ?Ev. st_eq; seq_close.
Qed.
Lemma lbodyA_flush : forall regs m1 m X mb lm dm r, 13 < ds_bi_valid X ->
  FI m1 m X -> LR regs mb lm dm r X -> 3 <= mb <= 18 -> 0 <= r <= mb -> 0 <= bufp < 2 ^ 64 -> BINV PBL X ->
  sb_room PBL X 3 -> (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X) c < 16) ->
  0 <= lm < 573 -> 0 <= dm < 60 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1218)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x1300)) : word) m' s6a_rom)
    /\ FIW m1 m m' (send_bits X (Len X TB (arr_get bl_order_a r)) 3)
    /\ LR R mb lm dm r (send_bits X (Len X TB (arr_get bl_order_a r)) 3)
    /\ (forall q : reg, reg_in q [1; 15; 25; 26; 27]%bv = false -> getr R q = getr regs q).
Proof.
  intros regs m1 m X mb lm dm r A1 HF HL Hmb Hr Hbufp HBI Hroom Hbl Hl Hd. pose proof HF as HF0. open_fi HF. lrd HL.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HBI as (Hbv & Hbb & Hpend). open_bits HF0 Hsc. unfold TfA_20.LR, sb_room in *.
  pose proof (bl_order_cellsA s6a_segs m trodA_ok6a HRC) as BO. cbn [tr_bl_order R6a] in BO.
  pose proof (bl_order_bound r) as Bor.
  assert (Btf : 0 <= TFB6u_1.tfF X 5 r < 19) by (cbn [TFB6u_1.tfF]; exact Bor).
  (* the tables' shadow (TreesApiF6a.TAB_SH_LO / TAB_SH_HI), its bounds computed to literals from AddrA *)
  pose proof (tfa_rT HH) as HRT'.
  let lo := eval vm_compute in TAB_SH_LO in let n := eval vm_compute in (TAB_SH_HI - TAB_SH_LO) in
  change (rng RNG lo n) in HRT'.
  pose proof (Hbl (arr_get bl_order_a r) ltac:(lia)) as Vc.
  assert (Ev : pb (ds_bl_tree_dl X) (arr_get bl_order_a r) = arr_get (ds_bl_tree_dl X) (arr_get bl_order_a r))
    by (apply CompressBlk6u_1.pb_small; lia).
  pose proof (TfA_1.fi_tab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF0) as HTAB.
  destruct HTAB as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HTBO & _).
  destruct (sh_byte s6a_segs m AddrA.d_bl_order 19 (r + AddrA.d_bl_order) HTBO ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(lia)) as (k & Hk8 & Hok & Hrk).
  unfold Len. cbn [tree_dl].
  pose proof (sb_nb_range X (arr_get (ds_bl_tree_dl X) (arr_get bl_order_a r))) as Hnb.
  specialize (Hroom ltac:(unfold Buf_size; lia)).
    assert (Ebv : ds_bi_valid (send_bits X (arr_get (ds_bl_tree_dl X) (arr_get bl_order_a r)) 3)
                  = ds_bi_valid X + 3 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_flush_eq by (unfold Buf_size; lia).
    destruct (Z.eq_dec k 0) as [K0|K0].
    + subst k.
      runl_o lbC 120%nat [false; false; false; false; false; false; false; false; false; false; false]
        [RVal (EVar 45); RVal (EApp1 5 (EVar 44)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 4 (EApp1 5 (EVar 44)));
         RVal (EVar 39); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0);
         RVal (ELit 0); RVal (EVar 40)]
        [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm; r; 0] X.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: run_post.
      d_fin HF0 HB HRC MS MP. cbn [TFB6u_1.tfF]. rewrite ?Ev. st_eq; seq_close.
    + pose proof (addr_slow1 (r + AddrA.d_bl_order) k ltac:(lia) Hok K0) as (Hsl0 & Hsl).
      runl_o lbC 120%nat [true; true; false; false; false; false; false; false; false; false; false; false]
        [RVal (EVar 45); RVal (EApp1 5 (EVar 44)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 4 (EApp1 5 (EVar 44)));
         RVal (EVar 39); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0);
         RVal (ELit 0); RVal (EVar 40)]
        [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm; r; k] X.
      6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
      all: run_post.
      d_fin HF0 HB HRC MS MP. cbn [TFB6u_1.tfF]. rewrite ?Ev. st_eq; seq_close.
Qed.
Lemma lbodyA : forall regs m1 m X mb lm dm r,
  FI m1 m X -> LR regs mb lm dm r X -> 3 <= mb <= 18 -> 0 <= r <= mb -> 0 <= bufp < 2 ^ 64 -> BINV PBL X ->
  sb_room PBL X 3 -> (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X) c < 16) ->
  0 <= lm < 573 -> 0 <= dm < 60 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1218)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x1300)) : word) m' s6a_rom)
    /\ FIW m1 m m' (send_bits X (Len X TB (arr_get bl_order_a r)) 3)
    /\ LR R mb lm dm r (send_bits X (Len X TB (arr_get bl_order_a r)) 3)
    /\ (forall q : reg, reg_in q [1; 15; 25; 26; 27]%bv = false -> getr R q = getr regs q).
Proof.
  intros regs m1 m X mb lm dm r HF HL Hmb Hr Hbufp HBI Hroom Hbl Hl Hd.
  destruct (Z.le_gt_cases (ds_bi_valid X) 13) as [A1|A1].
  - exact (lbodyA_keep regs m1 m X mb lm dm r A1 HF HL Hmb Hr Hbufp HBI Hroom Hbl Hl Hd).
  - exact (lbodyA_flush regs m1 m X mb lm dm r ltac:(lia) HF HL Hmb Hr Hbufp HBI Hroom Hbl Hl Hd).
Qed.

Definition LNEXT (mb r : Z) : word :=
  if r + 1 =? mb + 1 then ((waddr! (AddrA.f__tr_flush_block + 0x136c)) : word)
  else ((waddr! (AddrA.f__tr_flush_block + 0x1218)) : word).

(* +0x1300: the counter, the cursors, the loop test *)
Lemma lstepA : forall regs m1 m X mb lm dm r,
  FI m1 m X -> LR regs mb lm dm r X -> 3 <= mb <= 18 -> 0 <= r <= mb -> 0 <= bufp < 2 ^ 64 -> BINV PBL X ->
  0 <= lm < 573 -> 0 <= dm < 60 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1300)) : word) m s6a_rom)
           (mkst R (LNEXT mb r) m s6a_rom)
    /\ LR R mb lm dm (r + 1) X /\ (forall q : reg, reg_in q [5; 14; 28]%bv = false -> getr R q = getr regs q).
Proof.
  intros regs m1 m X mb lm dm r HF HL Hmb Hr Hbufp HBI Hl Hd. open_fi HF. lrd HL.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HBI as (Hbv & Hbb & Hpend). pose proof (tfa_pbl HH) as HPBL. unfold TfA_20.LR, LNEXT.
  destruct (Z.eqb_spec (r + 1) (mb + 1)) as [Er|Er].
  - runl lsC 8%nat [false] NoReads
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm; r; 0] X.
    all: run_post.
    lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
  - runl lsC 8%nat [true] NoReads
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm; r; 0] X.
    all: run_post.
    lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
Qed.

(* the loop, by induction on the ranks left (D6U/TFB6u_7.hloop) *)
Lemma lloopA : forall mb, 3 <= mb <= 18 -> forall lm dm, 0 <= lm < 573 -> 0 <= dm < 60 ->
  forall k (f : nat) r regs m1 m X,
  r + Z.of_nat k = mb + 1 -> (1 <= k)%nat -> (k <= f)%nat -> 0 <= r -> 0 <= bufp < 2 ^ 64 ->
  FI m1 m X -> LR regs mb lm dm r X -> BINV PBL X -> sat_ok PBL f X (mb + 1) r ->
  (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X) c < 16) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1218)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x136c)) : word) m' s6a_rom)
    /\ FIW m1 m m' (send_all_trees_loop f X (mb + 1) r)
    /\ LR R mb lm dm (mb + 1) (send_all_trees_loop f X (mb + 1) r)
    /\ (forall q : reg, reg_in q [1; 5; 14; 15; 25; 26; 27; 28]%bv = false -> getr R q = getr regs q).
Proof.
  intros mb Hmb lm dm Hl Hd. induction k as [|k IH]; intros f r regs m1 m X Hrk Hk Hf Hr0 Hbufp HF HL HBI Hok Hbl;
    [lia|].
  destruct f as [|f]; [lia|]. rewrite sat_loop_step. rewrite sat_ok_step in Hok.
  replace (r <? mb + 1) with true in Hok |- * by (symmetry; apply Z.ltb_lt; lia). destruct Hok as [Hroom Hok].
  destruct (lbodyA regs m1 m X mb lm dm r HF HL Hmb ltac:(lia) Hbufp HBI Hroom Hbl Hl Hd)
    as (R1 & ma & Hms1 & HF1 & HL1 & Hfr1).
  set (X' := send_bits X _ 3) in *.
  assert (HBI' : BINV PBL X') by (apply send_bits_BINV; [exact HBI | lia | exact Hroom]).
  destruct (lstepA R1 m1 ma X' mb lm dm r (fiw_fi _ _ _ _ HF1) HL1 Hmb ltac:(lia) Hbufp HBI' Hl Hd)
    as (R2 & Hms2 & HL2 & Hfr2).
  assert (Hbl' : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X') c < 16).
  { intros i Hi. subst X'. pose proof (sb_tree_dl_TB X (Len X TB (arr_get bl_order_a r)) 3) as E.
    cbn [tree_dl] in E. rewrite E. apply Hbl. exact Hi. }
  unfold LNEXT in Hms2.
  destruct k as [|k'].
  - replace (r + 1 =? mb + 1) with true in Hms2 by (symmetry; apply Z.eqb_eq; lia).
    rewrite sat_loop_done by lia. replace (r + 1) with (mb + 1) in HL2 by lia.
    exists R2, ma. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HF1|].
    split; [exact HL2|].
    intros q Hq. rewrite (Hfr2 q) by (eapply reg_in_sub; [|exact Hq]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hq]; reflexivity.
  - replace (r + 1 =? mb + 1) with false in Hms2 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH f (r + 1) R2 m1 ma X' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hbufp (fiw_fi _ _ _ _ HF1) HL2 HBI'
                 Hok Hbl')
      as (R3 & mc & Hms3 & HF3 & HL3 & Hfr3).
    exists R3, mc. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [exact (fiw_trans _ _ _ _ _ _ HF1 HF3)|]. split; [exact HL3|].
    intros q Hq. rewrite (Hfr3 q Hq). rewrite (Hfr2 q) by (eapply reg_in_sub; [|exact Hq]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hq]; reflexivity.
Qed.

End Walk.
End FXG.
