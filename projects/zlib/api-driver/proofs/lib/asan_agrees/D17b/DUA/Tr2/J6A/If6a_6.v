(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        If6a_6.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's exit (the twin of            's blk_EXIT): +0xd9c .. ret.
   The unused input bytes go back (len = bits >> 3), next_in / next_out / avail_in / avail_out / hold / bits are
   stored in U's order (so U's exit_mem6 is the exit memory), each store after its shadow check through the shadow
   pointers kept since the prologue (s2, 120(sp), t5, s0, 96(sp), 88(sp): all shz0), then the callee-saved registers
   come back from the frame and the function returns. One path (no branch but the checks). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition exit_rdsA : list (option expr) :=
  [RVal (ELit 0); RVal (EVar 45%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 46%nat); RVal (ELit 0);
   RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (ELit 0); RVal (EVar 49%nat);
   RVal (EVar 50%nat); RVal (EVar 51%nat); RVal (EVar 52%nat); RVal (EVar 53%nat); RVal (EVar 54%nat); RVal (EVar 55%nat); RVal (EVar 56%nat);
   RVal (EVar 57%nat); RVal (EVar 58%nat); RVal (EVar 59%nat); RVal (EVar 60%nat); RVal (EVar 61%nat); RVal (EVar 62%nat)].

Lemma shdiv_lt63 : forall x, 0 <= x < 2 ^ 63 -> 0 <= x / 2 ^ 3 + 2147450880 < 2 ^ 63.
Proof. intros x Hx. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia. Qed.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : iff_pre s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFIX6a DFIX6a S (is_lencode s)).
Local Notation DC := (codeptr_addr LFIX6a DFIX6a S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Variable A : ffshA s6a_segs mem sp ZP S I0 P0 WB (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) LFIX6a DFIX6a.
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrA.img_hi <= sp := proj1 (ifp_sp C). Let Hsp1 : sp + 240 < 2 ^ 63 := proj2 (ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (ifp_ZP C).
Let HS0 : 0 < S := proj1 (ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (ifp_S C).
Let HI0 : 0 <= I0 := proj1 (ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (ifp_WB C)).
Let Hd_spZ := ifp_d_spZ C. Let Hd_spS := ifp_d_spS C. Let Hd_spI := ifp_d_spI C. Let Hd_spP := ifp_d_spP C. Let Hd_spW := ifp_d_spW C.
Let Hd_PZ := ifp_d_PZ C. Let Hd_PS := ifp_d_PS C. Let Hd_PI := ifp_d_PI C. Let Hd_PW := ifp_d_PW C.
Let Hd_ZS := ifp_d_ZS C. Let Hd_ZI := ifp_d_ZI C. Let Hd_ZW := ifp_d_ZW C. Let Hd_SI := ifp_d_SI C. Let Hd_SW := ifp_d_SW C.
Let Hmap_sp := ifp_map_sp C. Let Hmap_P := ifp_map_P C. Let Hmap_Z := ifp_map_Z C. Let Hmap_S := ifp_map_S C.
Let Hnin0 : 0 <= ic_next_in c := proj1 (proj1 (ifp_r_in C)). Let Hnin1 : ic_next_in c <= IN := proj2 (proj1 (ifp_r_in C)).
Let Hain0 : 0 <= ic_avail_in c := proj1 (proj2 (ifp_r_in C)). Let Hain1 : ic_avail_in c < 2 ^ 32 := proj2 (proj2 (ifp_r_in C)).
Let Hnout0 : 0 <= ic_next_out c := proj1 (ifp_r_out C). Let Haout0 : 0 <= ic_avail_out c := proj1 (proj2 (ifp_r_out C)).
Let Hroom : ic_next_out c + ic_avail_out c <= ON := proj2 (proj2 (ifp_r_out C)).
Let Hbeg0 : 0 <= ir_out r - ic_avail_out c := proj1 (ifp_r_start C). Let Hbeg1 : ir_out r - ic_avail_out c <= ic_next_out c := proj2 (ifp_r_start C).
Let HON : ON < 2 ^ 32 := ifp_r_room C.
Let Hhold0 : 0 <= is_hold s := proj1 (ifp_r_hold C). Let Hhold1 : is_hold s < 2 ^ is_bits s := proj2 (ifp_r_hold C).
Let Hbits0 : 0 <= is_bits s := proj1 (ifp_r_bits C). Let Hbits1 : is_bits s < 64 := proj2 (ifp_r_bits C).
Let Hwsize0 : 0 <= is_wsize s := proj1 (proj1 (ifp_r_w C)). Let Hwsize1 : is_wsize s < 2 ^ 31 := proj2 (proj1 (ifp_r_w C)).
Let Hwhave0 : 0 <= is_whave s := proj1 (proj1 (proj2 (ifp_r_w C))). Let Hwhave1 : is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (ifp_r_w C))).
Let Hwnext0 : 0 <= is_wnext s := proj1 (proj2 (proj2 (ifp_r_w C))). Let Hwnext1 : is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (ifp_r_w C))).
Let Hlenbits0 : 0 <= is_lenbits s := proj1 (proj1 (ifp_r_lb C)). Let Hlenbits1 : is_lenbits s <= 15 := proj2 (proj1 (ifp_r_lb C)).
Let Hdistbits0 : 0 <= is_distbits s := proj1 (proj2 (ifp_r_lb C)). Let Hdistbits1 : is_distbits s <= 15 := proj2 (proj2 (ifp_r_lb C)).
Let Hsane0 : 0 <= is_sane s := proj1 (ifp_r_sane C). Let Hsane1 : is_sane s < 2 ^ 31 := proj2 (ifp_r_sane C).
Let Hlmask0 : 0 <= x_lmask X := proj1 (ffx_lmask_range C). Let Hlmask1 : x_lmask X < 65536 := proj2 (ffx_lmask_range C).
Let Hdmask0 : 0 <= x_dmask X := proj1 (ffx_dmask_range C). Let Hdmask1 : x_dmask X < 65536 := proj2 (ffx_dmask_range C).
Let Hlast0 : 0 <= x_last X := proj1 (ffx_last_range C). Let Hlast1 : x_last X <= IN + 2 ^ 32 := proj2 (ffx_last_range C).
Let Hend0 : 0 <= x_end X := proj1 (ffx_end_range C). Let Hend1 : x_end X <= ON + 2 ^ 32 := proj2 (ffx_end_range C).
Let Hxbeg0 : 0 <= x_beg X := proj1 (ffx_beg_range C). Let Hxbeg1 : x_beg X <= ic_next_out c := proj2 (ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (dc_bounds C)).
Let Hhold64 : is_hold s < 2 ^ 64 := hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ is_lenbits s := proj1 (lenbits_pow C). Let Hpow_lb1 : 2 ^ is_lenbits s <= 32768 := proj2 (lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ is_distbits s := proj1 (distbits_pow C). Let Hpow_db1 : 2 ^ is_distbits s <= 32768 := proj2 (distbits_pow C).
Let Hlmask_eq : x_lmask X = 2 ^ is_lenbits s - 1 := ffx_lmask_eq C. Let Hdmask_eq : x_dmask X = 2 ^ is_distbits s - 1 := ffx_dmask_eq C.
Let Hbeg_eq : x_beg X = ic_next_out c - (ir_out r - ic_avail_out c) := ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (ifp_align C). Let HalS : S mod 8 = 0 := proj2 (ifp_align C).
Let HI17 : 0 < I0 := proj1 (ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (ifp_hi C).
Let Hrng_f := fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | idtac]
  end.
Local Ltac kra_destr HK :=
  destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31 & K7 & K28 & K29 & K30 & K8 & K18).
(* the shadow facts on the memory m of a block (IfShA.memi_shf) *)
Local Ltac shf SV m ob HM :=
  destruct (memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

(* a code-table entry byte's shadow read (IfShA.ctab_sh0_rd), at whichever of the entry's 4 bytes the goal names *)
Local Ltac ct0fin := first [ assumption | exact (ifp_r_lencode C) | exact (ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 0); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 1); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 2); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 3); ct0fin] ].

Local Notation KRa := (@KREGSa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Notation MEMIa := (@MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
(*      (           ):          's text-local symex_open (Ifw1         ,     copy, word for word), the five
   assertions left open as goals; ob_sc in two parts as well *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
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
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := symex_cbn; symex_auto.

(* the separation goal when the shadow address is a kept pointer: `x / 8 + SHB + 1 <= b \/ c <= x / 8 + SHB` *)
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      match goal with
      | Ha : amem_rng ?a ?n |- _ =>
          pose proof (sh_apart_sub a n a n x b c Ha Ha ltac:(lia) ltac:(lia) ltac:(lia)); lia
      | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ =>
          pose proof (sh_apart_sub a n b' m' x b c Ha Hb ltac:(lia) ltac:(lia) ltac:(lia)); lia
      end
  end.
Local Ltac sgnA :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => change (2 ^ 3) with 8 in *; rewrite ?szwrap64_small by lia; first [lia | mlia | exfalso; mlia]
  end.

(*      (           ): ob_vb in two parts; sh_sep (ShadowSym) with its lias over the two range facts alone first,
   then sh_sep itself (sh_sepq) *)
Local Ltac ob_vb_a := cbn [vb_goals]; repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac ob_vb_b := symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sh_sepf :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); clear - Ha; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); clear - Ha Hb; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); clear - Ha; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); clear - Ha Hb; lia
              end ]
  end.
(* k70: the shadowed address may need context bounds (I0 + fin in the input range): a middle try that takes only a range
   whose base occurs in the address, checks the two frame-bound premises over the range facts first, and runs the
   membership lia with the context's disjunctions cleared *)
Local Ltac clear_dj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac sh_sepg :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub a n a n x b c Ha Ha); [ | clear - Ha; lia | clear - Ha; lia ]; clear_dj; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub a n b' m' x b c Ha Hb); [ | clear - Ha Hb; lia | clear - Ha Hb; lia ]; clear_dj; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub' a n a n x b c Ha Ha); [ | clear - Ha; lia | clear - Ha; lia ]; clear_dj; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub' a n b' m' x b c Ha Hb); [ | clear - Ha Hb; lia | clear - Ha Hb; lia ]; clear_dj; lia
              end ]
  end.
Local Ltac sh_sepq := first [ sh_sepf | sh_sepg | sh_sep ].
(*      (           ): sh_sep1 with its lias over the two range facts alone first, then sh_sep1 itself *)
Local Ltac sh_sep1f :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      match goal with
      | Ha : amem_rng ?a ?n |- _ =>
          let H := fresh "Hsa" in
          pose proof (sh_apart_sub a n a n x b c Ha Ha ltac:(clear - Ha; lia) ltac:(clear - Ha; lia) ltac:(clear - Ha; lia)) as H;
          clear - H; lia
      | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ =>
          let H := fresh "Hsa" in
          pose proof (sh_apart_sub a n b' m' x b c Ha Hb ltac:(clear - Ha Hb; lia) ltac:(clear - Ha Hb; lia) ltac:(clear - Ha Hb; lia)) as H;
          clear - H; lia
      end
  end.
Local Ltac sh_sep1q := first [ sh_sep1f | sh_sep1 ].
Lemma blk_EXITa : forall regs0 regs m fin fout hold bits,
  KRa regs -> fcells s6a_segs sp m (SAVEDa S P0 WB ZP regs0 X) ->
  (forall x : word, sp <= bv_unsigned x < sp + 240 -> m x <> None) ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> m x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> m x <> None) ->
  shz0 s6a_segs m ZP 112 -> shz0 s6a_segs m S 7176 ->
  getr regs0 1 = ra ->
  getr regs 14 = zw (I0 + fin) -> getr regs 17 = zw (P0 + fout) -> getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 0 <= fin <= IN -> bits / 8 <= fin -> 0 <= fout <= ON ->
  ic_next_in c <= fin ->
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xd9c)) : word) m s6a_rom)
              (mkst R ra (If6_6.exit_mem6 m ZP S I0 P0 (x_last X) (x_end X) fin fout hold bits) s6a_rom)
   /\ getr R 2 = zw (sp + 240)
   /\ (forall k : reg, In k [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr R k = getr regs0 k)
   /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
   /\ 0 <= hold mod 2 ^ (bits mod 8) < 2 ^ (bits mod 8).
Proof.
  intros regs0 regs m fin fout hold bits HK HS Wsp WZ WS ShZ ShS H1 H14 H17 H22 H23 Hbits Hhold Hfin Hfinlen Hfout HfinN.
  assert (HxlN : x_last X <= ic_next_in c + 2 ^ 32).
  { clear HS. cbn [x_last ffx_of]. rewrite wrap32_mod. pose proof (Z.mod_pos_bound (ic_avail_in c - 5) (2 ^ 32) ltac:(lia)). lia. }
  assert (Hu : forall k, 0 <= bv_unsigned (getr regs0 k) < 2 ^ 64) by (intros k; apply (u64_range (getr regs0 k))).
  pose proof (Hu 1%bv) as U1. pose proof (Hu 8%bv) as U8. pose proof (Hu 9%bv) as U9. pose proof (Hu 18%bv) as U18. pose proof (Hu 19%bv) as U19.
  pose proof (Hu 20%bv) as U20. pose proof (Hu 21%bv) as U21. pose proof (Hu 22%bv) as U22. pose proof (Hu 23%bv) as U23.
  pose proof (Hu 24%bv) as U24. pose proof (Hu 25%bv) as U25. pose proof (Hu 26%bv) as U26. pose proof (Hu 27%bv) as U27. clear Hu.
  unfold SAVEDa in HS. cbv beta zeta in HS.
  apply fcells_cons_inv in HS as [S232 HS]. apply fcells_cons_inv in HS as [S224 HS]. apply fcells_cons_inv in HS as [S216 HS].
  apply fcells_cons_inv in HS as [S208 HS]. apply fcells_cons_inv in HS as [S200 HS]. apply fcells_cons_inv in HS as [S192 HS].
  apply fcells_cons_inv in HS as [S184 HS]. apply fcells_cons_inv in HS as [S176 HS]. apply fcells_cons_inv in HS as [S168 HS].
  apply fcells_cons_inv in HS as [S160 HS]. apply fcells_cons_inv in HS as [S152 HS]. apply fcells_cons_inv in HS as [S144 HS].
  apply fcells_cons_inv in HS as [S136 HS]. apply fcells_cons_inv in HS as [S128 HS]. apply fcells_cons_inv in HS as [S120 HS].
  apply fcells_cons_inv in HS as [S112 HS]. apply fcells_cons_inv in HS as [S104 HS]. apply fcells_cons_inv in HS as [S96 HS].
  apply fcells_cons_inv in HS as [S88 _].
  unfold cell in S232, S224, S216, S208, S200, S192, S184, S176, S168, S160, S152, S144, S136, S120, S112, S104, S96, S88.
  rewrite shadow_of_div in S120, S96, S88.
  pose proof (Z.mod_pos_bound bits 8 ltac:(lia)) as Hb8.
  pose proof (Z.pow_pos_nonneg 2 (bits mod 8) ltac:(lia) ltac:(lia)) as Hp0.
  pose proof (Z.pow_le_mono_r 2 (bits mod 8) 7 ltac:(lia) ltac:(lia)) as Hp7. change (2 ^ 7) with 128 in Hp7.
  pose proof (Z.mod_pos_bound hold (2 ^ (bits mod 8)) Hp0) as Hhm.
  assert (Hlen : 0 <= bits / 8 < 8) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (L7 : Z.land bits 7 = bits mod 8) by (apply land7_mod; lia).
  assert (NM : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) (bits mod 8)) (-1)) = hold mod 2 ^ (bits mod 8)).
  { rewrite Z.land_comm. apply negmask_land; lia. }
  pose proof (shdiv_lt63 ZP ltac:(lia)) as B0. pose proof (shdiv_lt63 (ZP + 8) ltac:(lia)) as B8.
  pose proof (shdiv_lt63 (ZP + 24) ltac:(lia)) as B24. pose proof (shdiv_lt63 (ZP + 32) ltac:(lia)) as B32.
  pose proof (shdiv_lt63 (S + 96) ltac:(lia)) as B80. pose proof (shdiv_lt63 (S + 104) ltac:(lia)) as B88.
  assert (HZb : ZP + 112 <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_Z; lia).
  assert (HSb : S + 7176 <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_S; lia).
  pose proof HK as HK'. kra_destr HK. rewrite shadow_of_div in K18, K30, K8.
  pose proof Hd_spZ as HdspZ. pose proof Hd_spS as HdspS. pose proof Hd_ZS as HdZS. unfold sep in HdspZ, HdspS, HdZS.
  clear_layout.
  symex_open s6a_segs (CFG [] [] [EVar 50%nat] [] []) 80%nat [false; false; false; false; false; false] exit_rdsA
    [(23, EVar 32%nat); (14, EAdd (EVar 33%nat) (EVar 34%nat)); (17, EAdd (EVar 35%nat) (EVar 36%nat)); (22, EVar 37%nat);
     (27, EAdd (EVar 33%nat) (EVar 38%nat)); (26, EAdd (EVar 35%nat) (EVar 39%nat)); (12, EVar 40%nat); (2, EVar 41%nat);
     (18, EVar 42%nat); (30, EVar 43%nat); (8, EVar 44%nat);
     (29, EAdd (EVar 40%nat) (ELit 24)); (7, EAdd (EVar 40%nat) (ELit 8)); (28, EAdd (EVar 40%nat) (ELit 32))]
    [(32%nat, 64); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 2^64); (38%nat, 2^64); (39%nat, 2^64);
     (40%nat, 2^62); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 2^63);
     (45%nat, 2^63); (46%nat, 2^63); (47%nat, 2^63); (48%nat, 2^63); (49%nat, 2^63);
     (50%nat, 2^64); (51%nat, 2^64); (52%nat, 2^64); (53%nat, 2^64); (54%nat, 2^64); (55%nat, 2^64); (56%nat, 2^64); (57%nat, 2^64);
     (58%nat, 2^64); (59%nat, 2^64); (60%nat, 2^64); (61%nat, 2^64); (62%nat, 2^64)] NoRegions
    [bits; I0; fin; P0; fout; hold; x_last X; x_end X; ZP; sp;
     ZP / 2 ^ 3 + 2147450880; (ZP + 8) / 2 ^ 3 + 2147450880; (ZP + 32) / 2 ^ 3 + 2147450880;
     (ZP + 24) / 2 ^ 3 + 2147450880; (S + 96) / 2 ^ 3 + 2147450880; S + 96; (S + 104) / 2 ^ 3 + 2147450880; S + 104;
     bv_unsigned (getr regs0 1%bv); bv_unsigned (getr regs0 8%bv); bv_unsigned (getr regs0 9%bv); bv_unsigned (getr regs0 18%bv);
     bv_unsigned (getr regs0 19%bv); bv_unsigned (getr regs0 20%bv); bv_unsigned (getr regs0 21%bv); bv_unsigned (getr regs0 22%bv);
     bv_unsigned (getr regs0 23%bv); bv_unsigned (getr regs0 24%bv); bv_unsigned (getr regs0 25%bv); bv_unsigned (getr regs0 26%bv);
     bv_unsigned (getr regs0 27%bv)] NoVals F0 F0'
    (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xd9c)) : word) m s6a_rom) R HR Hfr Hms.
    (*      (           ): the assertions one goal per sentence (ob_sok 16, ob_vb 62, ob_sc 40 goals) *)
    5: ob_sok_a.
    20: ob_sok_b. 19: ob_sok_b. 18: ob_sok_b. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
    4: ob_fb.
    3: ob_vb_a.
    64: ob_vb_b. 63: ob_vb_b. 62: ob_vb_b. 61: ob_vb_b. 60: ob_vb_b. 59: ob_vb_b. 58: ob_vb_b. 57: ob_vb_b. 56: ob_vb_b. 55: ob_vb_b. 54: ob_vb_b. 53: ob_vb_b. 52: ob_vb_b. 51: ob_vb_b. 50: ob_vb_b. 49: ob_vb_b. 48: ob_vb_b. 47: ob_vb_b. 46: ob_vb_b. 45: ob_vb_b. 44: ob_vb_b. 43: ob_vb_b. 42: ob_vb_b. 41: ob_vb_b. 40: ob_vb_b. 39: ob_vb_b. 38: ob_vb_b. 37: ob_vb_b. 36: ob_vb_b. 35: ob_vb_b. 34: ob_vb_b. 33: ob_vb_b. 32: ob_vb_b. 31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
    2: ob_pins.
    1: ob_sc_a.
    40: ob_sc_b. 39: ob_sc_b. 38: ob_sc_b. 37: ob_sc_b. 36: ob_sc_b. 35: ob_sc_b. 34: ob_sc_b. 33: ob_sc_b. 32: ob_sc_b. 31: ob_sc_b. 30: ob_sc_b. 29: ob_sc_b. 28: ob_sc_b. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
  (*      (           ): the 6 all: sentences here, one goal per sentence (13 goals, last first) *)
  13: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  12: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  11: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  10: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  9: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  8: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  7: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  6: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  5: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  4: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  3: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  2: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  1: (try side); (try sh_sepq); (try sh_sep1q); (try sh_rd); (guards); (try sgnA).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "EXITA-LEFT" G end.
  rewrite H1 in Hms.
  exists R. split.
  { match type of Hms with msteps _ _ (mkst _ _ ?mm _) =>
      match goal with |- msteps _ _ (mkst _ _ ?em _) => replace em with mm; [exact Hms|] end end.
    unfold If6_6.exit_mem6. change (2 ^ 3) with 8.
    first [ apply If6_6.wb_congr; [| apply If6_6.le_congr; first [rewrite L7; reflexivity | lia]] ].
    first [ apply If6_6.wb_congr; [| apply If6_6.le_congr; first [exact NM | rewrite L7, NM; reflexivity | rewrite L7; exact NM]] ].
    first [ apply If6_6.wb_congr; [| rewrite If6_6.le4_wrap32; apply If6_6.le4_eqm; rewrite ?If6_6.eqm32_szwrap_add;
                                      apply (f_equal (fun z => z mod 2 ^ 32)); lia] ].
    first [ apply If6_6.wb_congr; [| rewrite If6_6.le4_wrap32; apply If6_6.le4_eqm; rewrite ?If6_6.eqm32_szwrap_add;
                                      apply (f_equal (fun z => z mod 2 ^ 32)); lia] ].
    first [ apply If6_6.wb_congr; [| apply If6_6.le_congr; lia] ].
    first [ apply If6_6.wb_congr; [reflexivity | apply If6_6.le_congr; lia] ]. }
  symex_reg HR (2%bv : reg) as A2.
  split; [rewrite A2; f_equal; lia|].
  split.
  { intros k Hk. cbn in Hk.
    repeat (destruct Hk as [<-|Hk]; [lazymatch goal with |- getr _ ?n = _ => let Q := fresh in symex_reg HR n as Q; rewrite Q; first [reflexivity | apply zw_u] end|]).
    destruct Hk. }
  split; [apply Hfr; reflexivity|]. split; [apply Hfr; reflexivity|]. exact Hhm.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
