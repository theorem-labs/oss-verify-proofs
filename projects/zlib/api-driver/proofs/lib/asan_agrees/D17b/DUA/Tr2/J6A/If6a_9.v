(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        If6a_9.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's copy after a window part (the twins of J6U/If6_5.v's w3 /
   w3_trip / w3_loop / w3_tail): `while (len > 2)` three bytes a turn from t1 (window or output) to t2 by an index a3
   (+0xa4c: a3 := 0; three byte segments +0xa50 / +0xa80 / +0xab0, each with the source byte's and the destination
   byte's shadow checks), the end of the turns (+0xb38: t1 += a3, t2 += a3), and the one- or two-byte tail (+0x9c0 /
   +0x9c4 / +0x9f4), which reloads t2 := ra, t4, s0 (KREGSa again) and reaches the loop test +0x3b8. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_5I.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_4.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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

Local Notation KC := (@KCa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31).
Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
Local Ltac slow1 x k E Ha := first [ pose proof (addr_slow1 x k ltac:(lia) Ha E) | pose proof I ].
Local Ltac post_bnd := first [ lia | rewrite ?Z.mod_small by lia; lia | mlia ].

(** the source byte's shadow check, whichever buffer the source is in (window: shz WB WN; output: shz P0 ON) *)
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
Lemma src_sh_byte : forall SV m ob bnd fr, MEMIa SV m ob -> src_ok WN bnd fr -> bnd <= ON ->
  exists k, 0 <= k < 8 /\ addr_ok (faddr WB P0 fr) k
    /\ exists bs, rdn s6a_segs m (zw (faddr WB P0 fr / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = k.
Proof.
  intros SV m ob bnd fr HM Hs Hb.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).
  destruct fr as [i|i]; cbn [faddr src_ok] in *.
  - specialize (ShW ltac:(lia)). apply (sh_byte s6a_segs m WB WN); [exact ShW | lia | lia | lia | lia].
  - specialize (ShP ltac:(lia)). apply (sh_byte s6a_segs m P0 ON); [exact ShP | lia | lia | lia | lia].
Qed.

Lemma faddr_bnd : forall bnd fr, src_ok WN bnd fr -> bnd <= ON -> 0 <= faddr WB P0 fr /\ faddr WB P0 fr + 1 < 2 ^ 63.
Proof. intros bnd fr H Hb. exact (faddr_range C bnd fr H Hb). Qed.

(** C3 segment 0: +0xa50 .. +0xa80, src = t1 + j, dst = t2 + j *)
Lemma blk_C3b0a : forall SV m ob fr fout (j : nat) regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 6 = zw (faddr WB P0 fr) -> getr regs 7 = zw (P0 + fout) -> getr regs 13 = zw (Z.of_nat j) ->
  0 <= faddr WB P0 fr -> Z.of_nat j < 2 ^ 31 -> 0 <= fout -> fout + Z.of_nat j + 1 <= ON -> src_ok WN (fout + Z.of_nat j) (fr_add fr j) ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0xa80)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa SV m' (arr_set ob (fout + Z.of_nat j) (fval (is_window s) ob (fr_add fr j)))
   /\ getr R 11 = zw (faddr WB P0 fr + Z.of_nat j) /\ getr R 17 = zw (P0 + fout + Z.of_nat j)
   /\ (forall q, reg_in q [10; 11; 15; 16; 17]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout j regs HK HM H6 H7 H13 Fa0 Hj Hfo Hfo1 Hsrc.
  pose proof (fval_byte C SV m ob (fout + Z.of_nat j) (fr_add fr j) HM Hsrc ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C SV m ob (fout + Z.of_nat j) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (faddr_bnd _ _ Hsrc ltac:(lia)) as Fa. rewrite faddr_add in Fa.
  destruct (src_sh_byte SV m ob _ _ HM Hsrc ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1). rewrite faddr_add in Ha1, RK1.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fout + Z.of_nat j) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (faddr WB P0 fr + Z.of_nat j) k1 E1 Ha1; slow1 (P0 + fout + Z.of_nat j) k2 E2 Ha2.
    (*      (           ): the run on each of the 4 goals of the line above, each in its own sentences, last first *)
    4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2) [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(6, EVar 32%nat); (7, EVar 33%nat); (13, EVar 34%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 8); (36%nat, 8); (37%nat, 256)] NoRegions
      [faddr WB P0 fr; P0 + fout; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr j)] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) m s6a_rom) R HR Hfr Hms).
    8: ob_sok. 7: ob_fb. 6: ob_vb. 5: ob_pins. 4: ob_sc.
    3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2) [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(6, EVar 32%nat); (7, EVar 33%nat); (13, EVar 34%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 8); (36%nat, 8); (37%nat, 256)] NoRegions
      [faddr WB P0 fr; P0 + fout; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr j)] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) m s6a_rom) R HR Hfr Hms).
    7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
    2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2) [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(6, EVar 32%nat); (7, EVar 33%nat); (13, EVar 34%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 8); (36%nat, 8); (37%nat, 256)] NoRegions
      [faddr WB P0 fr; P0 + fout; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr j)] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) m s6a_rom) R HR Hfr Hms).
    6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2) [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(6, EVar 32%nat); (7, EVar 33%nat); (13, EVar 34%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^31); (35%nat, 8); (36%nat, 8); (37%nat, 256)] NoRegions
      [faddr WB P0 fr; P0 + fout; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr j)] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  (*      (           ): the 4 all: sentences here, one goal per sentence (16 goals, last first) *)
  16: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  15: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  14: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  13: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  12: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  11: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  10: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  9: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  8: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  7: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  6: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  5: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  4: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  3: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  2: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  1: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j) (fr_add fr j)); [exact HM | exact Hsrc | lia | rewrite faddr_add; lia])); (try post_bnd); (guards).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "C3B0-LEFT" G end.
  all: replace (P0 + fout + Z.of_nat j) with (P0 + (fout + Z.of_nat j)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [exact HM1|].
  all: symex_reg HR (11%bv : reg) as A11; symex_reg HR (17%bv : reg) as A17.
  all: split; [rewrite A11; f_equal; post_bnd|]. all: split; [rewrite A17; f_equal; post_bnd|]. all: fr_weak Hfr.
Qed.

(** C3 segment 1: +0xa80 .. +0xab0, the second byte (a1 = src, a7 = dst) *)
Lemma blk_C3b1a : forall SV m ob fr fout (j : nat) regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 11 = zw (faddr WB P0 fr + Z.of_nat j) -> getr regs 17 = zw (P0 + fout + Z.of_nat j) ->
  0 <= faddr WB P0 fr -> Z.of_nat j < 2 ^ 31 -> 0 <= fout -> fout + Z.of_nat j + 2 <= ON -> src_ok WN (fout + Z.of_nat j + 1) (fr_add fr (j + 1)) ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa80)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa SV m' (arr_set ob (fout + Z.of_nat j + 1) (fval (is_window s) ob (fr_add fr (j + 1))))
   /\ (forall q, reg_in q [10; 15; 16; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout j regs HK HM H11 H17 Fa0 Hj Hfo Hfo1 Hsrc.
  pose proof (fval_byte C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1)) HM Hsrc ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C SV m ob (fout + Z.of_nat j + 1) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (faddr_bnd _ _ Hsrc ltac:(lia)) as Fa. rewrite faddr_add, Nat2Z.inj_add in Fa.
  destruct (src_sh_byte SV m ob _ _ HM Hsrc ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1). rewrite faddr_add, Nat2Z.inj_add in Ha1, RK1.
  replace (faddr WB P0 fr + (Z.of_nat j + Z.of_nat 1)) with (faddr WB P0 fr + Z.of_nat j + 1) in Ha1, RK1 by lia.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fout + Z.of_nat j + 1) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (faddr WB P0 fr + Z.of_nat j + 1) k1 E1 Ha1; slow1 (P0 + fout + Z.of_nat j + 1) k2 E2 Ha2.
    (*      (           ): the run on each of the 4 goals of the line above, each in its own sentences, last first *)
    4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 8); (35%nat, 8); (36%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 1))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa80)) : word) m s6a_rom) R HR Hfr Hms).
    8: ob_sok. 7: ob_fb. 6: ob_vb. 5: ob_pins. 4: ob_sc.
    3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 8); (35%nat, 8); (36%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 1))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa80)) : word) m s6a_rom) R HR Hfr Hms).
    7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
    2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 8); (35%nat, 8); (36%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 1))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa80)) : word) m s6a_rom) R HR Hfr Hms).
    6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2) [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 8); (35%nat, 8); (36%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 1))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa80)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  (*      (           ): the 4 all: sentences here, one goal per sentence (16 goals, last first) *)
  16: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  15: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  14: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  13: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  12: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  11: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  10: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  9: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  8: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  7: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  6: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  5: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  4: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  3: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  2: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  1: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 1) (fr_add fr (j + 1))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try post_bnd); (guards).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "C3B1-LEFT" G end.
  all: replace (P0 + fout + Z.of_nat j + 1) with (P0 + (fout + Z.of_nat j + 1)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [exact HM1|]. all: fr_weak Hfr.
Qed.

(** C3 segment 2: +0xab0 .. +0xa50 (another turn) / +0xb38, the third byte, len -= 3, j += 3 *)
Lemma blk_C3b2a : forall SV m ob fr fout (j : nat) len regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 11 = zw (faddr WB P0 fr + Z.of_nat j) -> getr regs 17 = zw (P0 + fout + Z.of_nat j) ->
  getr regs 8 = zw len -> getr regs 13 = zw (Z.of_nat j) ->
  0 <= faddr WB P0 fr -> Z.of_nat j < 2 ^ 31 -> 0 <= fout -> fout + Z.of_nat j + 3 <= ON -> src_ok WN (fout + Z.of_nat j + 2) (fr_add fr (j + 2)) ->
  3 <= len < 2 ^ 17 ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m s6a_rom)
                 (mkst R (if 2 <? len - 3 then ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) else ((waddr! (AddrA.f_inflate_fast + 0xb38)) : word)) m' s6a_rom)
   /\ KC R /\ MEMIa SV m' (arr_set ob (fout + Z.of_nat j + 2) (fval (is_window s) ob (fr_add fr (j + 2))))
   /\ getr R 8 = zw (len - 3) /\ getr R 13 = zw (Z.of_nat j + 3)
   /\ (forall q, reg_in q [8; 10; 11; 13; 15; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout j len regs HK HM H11 H17 H8 H13 Fa0 Hj Hfo Hfo1 Hsrc Hlen.
  pose proof (fval_byte C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2)) HM Hsrc ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C SV m ob (fout + Z.of_nat j + 2) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (faddr_bnd _ _ Hsrc ltac:(lia)) as Fa. rewrite faddr_add, Nat2Z.inj_add in Fa.
  destruct (src_sh_byte SV m ob _ _ HM Hsrc ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1). rewrite faddr_add, Nat2Z.inj_add in Ha1, RK1.
  replace (faddr WB P0 fr + (Z.of_nat j + Z.of_nat 2)) with (faddr WB P0 fr + Z.of_nat j + 2) in Ha1, RK1 by lia.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fout + Z.of_nat j + 2) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.ltb_spec 2 (len - 3)) as [Hc|Hc];
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (faddr WB P0 fr + Z.of_nat j + 2) k1 E1 Ha1; slow1 (P0 + fout + Z.of_nat j + 2) k2 E2 Ha2.
    (*      (           ): the run on each of the 8 goals of the line above, each in its own sentences, last first *)
    8: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (8, EVar 34%nat); (13, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 2))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m s6a_rom) R HR Hfr Hms).
    12: ob_sok. 11: ob_fb. 10: ob_vb. 9: ob_pins. 8: ob_sc.
    7: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (8, EVar 34%nat); (13, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 2))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m s6a_rom) R HR Hfr Hms).
    11: ob_sok. 10: ob_fb. 9: ob_vb. 8: ob_pins. 7: ob_sc.
    6: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (8, EVar 34%nat); (13, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 2))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m s6a_rom) R HR Hfr Hms).
    10: ob_sok. 9: ob_fb. 8: ob_vb. 7: ob_pins. 6: ob_sc.
    5: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (8, EVar 34%nat); (13, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 2))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m s6a_rom) R HR Hfr Hms).
    9: ob_sok. 8: ob_fb. 7: ob_vb. 6: ob_pins. 5: ob_sc.
    4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (8, EVar 34%nat); (13, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 2))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m s6a_rom) R HR Hfr Hms).
    8: ob_sok. 7: ob_fb. 6: ob_vb. 5: ob_pins. 4: ob_sc.
    3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (8, EVar 34%nat); (13, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 2))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m s6a_rom) R HR Hfr Hms).
    7: ob_sok. 6: ob_fb. 5: ob_vb. 4: ob_pins. 3: ob_sc.
    2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (8, EVar 34%nat); (13, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 2))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m s6a_rom) R HR Hfr Hms).
    6: ob_sok. 5: ob_fb. 4: ob_vb. 3: ob_pins. 2: ob_sc.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Hc with 2 < _ => constr:([true]) | _ => constr:([false]) end in
    symex_open s6a_segs fastCa 30%nat (d1 ++ d2 ++ d3) [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(11, EVar 32%nat); (17, EVar 33%nat); (8, EVar 34%nat); (13, EVar 35%nat); (31, ELit 2); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 8); (37%nat, 8); (38%nat, 256)] NoRegions
      [faddr WB P0 fr + Z.of_nat j; P0 + fout + Z.of_nat j; len; Z.of_nat j; k1; k2; fval (is_window s) ob (fr_add fr (j + 2))] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xab0)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  (*      (           ): the 4 all: sentences here, one goal per sentence (40 goals, last first) *)
  40: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  39: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  38: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  37: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  36: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  35: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  34: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  33: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  32: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  31: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  30: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  29: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  28: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  27: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  26: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  25: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  24: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  23: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  22: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  21: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  20: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  19: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  18: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  17: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  16: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  15: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  14: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  13: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  12: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  11: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  10: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  9: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  8: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  7: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  6: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  5: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  4: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  3: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  2: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  1: (try side); (try (eapply (src_read C SV m ob (fout + Z.of_nat j + 2) (fr_add fr (j + 2))); [exact HM | exact Hsrc | lia | rewrite faddr_add, Nat2Z.inj_add; lia])); (try (rewrite ?szwrap32_small by lia; post_bnd)); (guards).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "C3B2-LEFT" G end.
  all: replace (P0 + fout + Z.of_nat j + 2) with (P0 + (fout + Z.of_nat j + 2)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: split; [exact HM1|].
  all: symex_reg HR (8%bv : reg) as A8; symex_reg HR (13%bv : reg) as A13.
  all: split; [rewrite A8; f_equal; rewrite ?szwrap32_small by lia; lia|].
  all: split; [rewrite A13; f_equal; lia|]. all: fr_weak Hfr.
Qed.

Local Ltac frs Hr := first [ reflexivity | eapply reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.

Lemma srcn_byteA : forall fout fr (j k : nat) n, If6_5I.srcn_ok WN (fout + Z.of_nat j) (fr_add fr j) n -> Z.of_nat k < n ->
  src_ok WN (fout + Z.of_nat j + Z.of_nat k) (fr_add fr (j + k)).
Proof.
  intros fout [i|i] j k n H Hk; rewrite ?fr_add_win, ?fr_add_out in *; unfold If6_5I.srcn_ok in H; cbn [src_ok] in *; lia.
Qed.

Lemma cblit3A : forall win fr ob o (j : nat),
  cblit win (fr_add fr j) ob o 3
  = arr_set (arr_set (arr_set ob o (fval win ob (fr_add fr j))) (o + 1)
             (fval win (arr_set ob o (fval win ob (fr_add fr j))) (fr_add fr (j + 1)))) (o + 2)
            (fval win (arr_set (arr_set ob o (fval win ob (fr_add fr j))) (o + 1)
             (fval win (arr_set ob o (fval win ob (fr_add fr j))) (fr_add fr (j + 1)))) (fr_add fr (j + 2))).
Proof.
  intros win fr ob o j. rewrite (fr_add_add j 1 fr), (fr_add_add j 2 fr). cbn [cblit fr_add].
  replace (o + 2) with (o + 1 + 1) by lia. reflexivity.
Qed.

(** C3a: +0xa4c .. +0xa50, the index a3 := 0 *)
Lemma blk_C3aA : forall m regs, KC regs ->
  exists R, msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa4c)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) m s6a_rom)
   /\ KC R /\ getr R 13 = zw 0 /\ (forall q, reg_in q [13]%bv = false -> getr R q = getr regs q).
Proof.
  intros m regs HK. pose proof HK as HK'. kca_destr HK. clear_layout.
  symex_open s6a_segs fastCa 3%nat NoDirs NoReads (@nil (Z * expr)) (@nil (nat * Z)) NoRegions (@nil Z) NoVals F0 F0'
    (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa4c)) : word) m s6a_rom) R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try side.
  exists R. split; [exact Hms|]. split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A13; rewrite A13; reflexivity | fr_weak Hfr].
Qed.

(** one turn of the copy3 loop: three bytes *)
Lemma c3_tripA : forall SV m ob fr fout (j : nat) len regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 6 = zw (faddr WB P0 fr) -> getr regs 7 = zw (P0 + fout) -> getr regs 13 = zw (Z.of_nat j) -> getr regs 8 = zw len ->
  0 <= faddr WB P0 fr -> 3 <= len < 2 ^ 17 -> 0 <= fout -> Z.of_nat j + 3 < 2 ^ 31 -> fout + Z.of_nat j + 3 <= ON ->
  If6_5I.srcn_ok WN (fout + Z.of_nat j) (fr_add fr j) 3 ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) m s6a_rom)
                 (mkst R (if 2 <? len - 3 then ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) else ((waddr! (AddrA.f_inflate_fast + 0xb38)) : word)) m' s6a_rom)
   /\ KC R /\ MEMIa SV m' (cblit (is_window s) (fr_add fr j) ob (fout + Z.of_nat j) 3)
   /\ getr R 13 = zw (Z.of_nat j + 3) /\ getr R 8 = zw (len - 3)
   /\ (forall q, reg_in q [8; 10; 11; 13; 15; 16; 17; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout j len regs HK HM H6 H7 H13 H8 Fa0 Hlen Hfo Hj Hfo3 Hsrc.
  pose proof (srcn_byteA fout fr j 0 3 Hsrc ltac:(lia)) as S0. rewrite Nat.add_0_r in S0. change (Z.of_nat 0) with 0 in S0. rewrite Z.add_0_r in S0.
  pose proof (srcn_byteA fout fr j 1 3 Hsrc ltac:(lia)) as S1. change (Z.of_nat 1) with 1 in S1.
  pose proof (srcn_byteA fout fr j 2 3 Hsrc ltac:(lia)) as S2. change (Z.of_nat 2) with 2 in S2.
  destruct (blk_C3b0a SV m ob fr fout j regs HK HM H6 H7 H13 Fa0 ltac:(lia) Hfo ltac:(lia) S0)
    as (R1 & m1 & Hms1 & HK1 & HM1 & A11 & A17 & Hfr1).
  destruct (blk_C3b1a SV m1 _ fr fout j R1 HK1 HM1 A11 A17 Fa0 ltac:(lia) Hfo ltac:(lia) S1)
    as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
  destruct (blk_C3b2a SV m2 _ fr fout j len R2 HK2 HM2 ltac:(via1 Hfr2 A11) ltac:(via1 Hfr2 A17)
              ltac:(rewrite (Hfr2 8%bv eq_refl), (Hfr1 8%bv eq_refl); exact H8)
              ltac:(rewrite (Hfr2 13%bv eq_refl), (Hfr1 13%bv eq_refl); exact H13) Fa0 ltac:(lia) Hfo ltac:(lia) S2 Hlen)
    as (R3 & m3 & Hms3 & HK3 & HM3 & B8 & B13 & Hfr3).
  exists R3, m3. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HK3|].
  split; [rewrite cblit3A; exact HM3|].
  split; [exact B13|]. split; [exact B8|]. fr_chain3 Hfr3 Hfr2 Hfr1.
Qed.

Lemma c3_loopA : forall k SV m ob fr fout (j : nat) rem regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 6 = zw (faddr WB P0 fr) -> getr regs 7 = zw (P0 + fout) -> getr regs 13 = zw (Z.of_nat j) ->
  getr regs 8 = zw (3 * Z.of_nat k + rem) ->
  0 <= faddr WB P0 fr -> (1 <= k)%nat -> 0 <= rem <= 2 -> 3 * Z.of_nat k + rem < 2 ^ 17 -> 0 <= fout -> Z.of_nat j + 3 * Z.of_nat k < 2 ^ 31 ->
  fout + Z.of_nat j + 3 * Z.of_nat k <= ON -> If6_5I.srcn_ok WN (fout + Z.of_nat j) (fr_add fr j) (3 * Z.of_nat k) ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0xa50)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0xb38)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa SV m' (cblit (is_window s) (fr_add fr j) ob (fout + Z.of_nat j) (3 * k))
   /\ getr R 13 = zw (Z.of_nat j + 3 * Z.of_nat k) /\ getr R 8 = zw rem
   /\ (forall q, reg_in q [8; 10; 11; 13; 15; 16; 17; 29]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob fr fout j rem regs HK HM H6 H7 H13 H8 Fa0 Hk Hrem Hlen Hfo Hj HfoN Hsrc; [lia|].
  assert (Hs3 : If6_5I.srcn_ok WN (fout + Z.of_nat j) (fr_add fr j) 3).
  { destruct fr as [i|i]; rewrite ?fr_add_win, ?fr_add_out in *; unfold If6_5I.srcn_ok in *; lia. }
  destruct (c3_tripA SV m ob fr fout j (3 * Z.of_nat (Datatypes.S k) + rem) regs HK HM H6 H7 H13 H8 Fa0 ltac:(lia) Hfo ltac:(lia) ltac:(lia) Hs3)
    as (R1 & m1 & Hms1 & HK1 & HM1 & A13 & A8 & Hfr1).
  destruct k as [|k'].
  - replace (2 <? 3 * Z.of_nat 1 + rem - 3) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    exists R1, m1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HM1|].
    split; [rewrite A13; f_equal; lia|]. split; [rewrite A8; f_equal; lia| exact Hfr1].
  - replace (2 <? 3 * Z.of_nat (Datatypes.S (Datatypes.S k')) + rem - 3) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH SV m1 _ fr fout (j + 3)%nat rem R1 HK1 HM1 ltac:(via1 Hfr1 H6) ltac:(via1 Hfr1 H7)
                 ltac:(rewrite A13; f_equal; lia) ltac:(rewrite A8; f_equal; lia) Fa0 ltac:(lia) Hrem ltac:(lia) Hfo ltac:(lia) ltac:(lia)
                 ltac:(destruct fr as [i|i]; rewrite ?fr_add_win, ?fr_add_out in *; unfold If6_5I.srcn_ok in *; lia))
      as (R2 & m2 & Hms2 & HK2 & HM2 & B13 & B8 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|].
    split; [replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia; rewrite cblit_add, <- fr_add_add;
            replace (fout + Z.of_nat j + Z.of_nat 3) with (fout + Z.of_nat (j + 3)) by lia; exact HM2|].
    split; [rewrite B13; f_equal; lia|]. split; [exact B8|]. fr_chain2 Hfr2 Hfr1.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
