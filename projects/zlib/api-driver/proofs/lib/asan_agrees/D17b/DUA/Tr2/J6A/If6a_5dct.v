(*              part 2 (If6a_5dct) of the split of D17b/DUA/Tr2/J6A/If6a_5 edition a (md5         ),                   (envoy id         ),      envoy id           a MOVE; this part holds blk_DCT1a / blk_DCT2a (and their Qed-cut Section lemmas). Every declaration keeps its name and statement; If6a_5 re-exports both parts. *)
(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        If6a_5.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's copy from the output (the twin of            's do3 /
   do3_trip / do3_loop / do3_tail): `from = out - dist`, then three bytes a turn while len > 2, then one or two.
   - DC0 (+0x6d4 .. +0x6f0): spills t3 (&avail_out) to 0(sp), t3 := t5, t5 := t2, the index t4 := 0, s2 := from;
   - one turn is three byte segments (+0x6f0 / +0x724 / +0x754, stops of fastCa), each with the source byte's and
     the destination byte's shadow checks (both in the output buffer: shz, so 4 runs a segment);
   - the tail DCT1 / DCT2 reloads everything (KREGSa again) and reaches the loop test +0x3b8. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_5dc.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the direct copy's fourth spill: t3 (&avail_out) at 0(sp) *)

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
Local Ltac post_bnd := first [ lia | rewrite ?Z.mod_small by lia; lia ].

(*      (           ): ob_vb in two parts (as in If6a_5dc) *)
Local Ltac ob_vb_a := cbn [vb_goals]; repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac ob_vb_b := symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
(** DCT1: +0x7dc .. +0x3b8 (rem = 0 or 1: the reloads, KREGSa again) / +0x820 (rem = 2): the tail's first byte *)
(*      (           ): blk_DCT1a's Qed (2.5-2.7 s) split by its rem cases: blk_DCT1a_r0 / _r1 / _r2 are its
   statement with one added premise, proved by its own proof text (the other cases closed by exfalso; lia);
   blk_DCT1a applies them (statement unchanged) *)
Lemma blk_DCT1a_r0 : forall SV m ob dist fo0 i rem regs, rem = 0 ->
  KC regs -> MEMIa (SVcopy ZP SV) m ob ->
  getr regs 17 = zw (P0 + fo0) -> getr regs 18 = zw (P0 + fo0 - dist) -> getr regs 13 = zw (- dist) ->
  getr regs 29 = zw i -> getr regs 8 = zw rem -> getr regs 28 = zw (shadow_of (ZP + 8)) -> getr regs 30 = zw (ZP + 8) ->
  0 <= rem <= 2 -> 1 <= dist <= fo0 -> dist < 2 ^ 17 -> 0 <= i < 2 ^ 31 -> fo0 + i + rem <= ON ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom)
                 (mkst R (if rem =? 2 then ((waddr! (AddrA.f_inflate_fast + 0x820)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word)) m' s6a_rom)
   /\ KC R /\ MEMIa (SVcopy ZP SV) m' (cblit (is_window s) (FOut (fo0 + i - dist)) ob (fo0 + i) (if rem =? 2 then 1%nat else Z.to_nat rem))
   /\ (rem <> 2 -> KRa R /\ getr R 17 = zw (P0 + (fo0 + i + rem)))
   /\ (rem = 2 -> getr R 6 = zw (P0 + fo0 - dist + i) /\ getr R 11 = zw (P0 + fo0 + i) /\ getr R 18 = zw (shadow_of ZP)
                  /\ getr R 17 = zw (P0 + fo0) /\ getr R 13 = zw (- dist) /\ getr R 29 = zw i /\ getr R 8 = zw 2
                  /\ getr R 28 = zw (shadow_of (ZP + 8)) /\ getr R 30 = zw (ZP + 8))
   /\ (forall q, reg_in q [6; 7; 8; 10; 11; 15; 16; 17; 18; 28; 29; 30]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob dist fo0 i rem regs HrC HK HM H17 H18 H13 H29 H8 H28 H30 Hrem Hd Hd17 Hi Hfo.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy0 SV)) as S0. unfold cell in S0.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy24 SV)) as S24. unfold cell in S24.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy56 SV)) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy48 SV)) as S48. unfold cell in S48.
  rewrite Z.add_0_r in S0.
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0. pose proof (sh_lt63 (ZP + 8) ltac:(lia)) as Hsh8.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32.
  pose proof (MEMI_map_P _ m ob HM) as WP. pose proof Hd_spP as HdspP. unfold sep in HdspP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (Z.eq_dec rem 0) as [R0|R0].
  - subst rem. clear_layout.
    symex_open s6a_segs fastCa 20%nat [true] [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
      [(17, EVar 32%nat); (18, EVar 33%nat); (13, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat); (8, ELit 0); (28, EVar 36%nat); (30, EVar 37%nat);
       (2, EVar 38%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
       (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 2^63)] NoRegions
      [P0 + fo0; P0 + fo0 - dist; dist; i; shadow_of (ZP + 8); ZP + 8; sp; 0; 0; ZP + 32; shadow_of ZP; ZP + 24;
       shadow_of (ZP + 32)] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom) R HR Hfr Hms.
      (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 22, ob_sc - goals) *)
      5: ob_sok.
      4: ob_fb.
      3: ob_vb_a.
      24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
      2: ob_pins.
      1: ob_sc.
    all: try side. all: try post_bnd. all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DCT1A-LEFT-0" G end.
    exists R, m. split; [exact Hms|]. split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [cbn [Z.to_nat cblit]; exact HM|].
    split; [intros _; split;
            [ apply KCa_KREGSa; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity | | | | | | ];
              lazymatch goal with |- getr _ ?q = _ => let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; reflexivity end
            | symex_reg HR (17%bv : reg) as A17; rewrite A17; f_equal; post_bnd ] |].
    split; [intros Hc; discriminate Hc|]. fr_weak Hfr.
  - exfalso; lia.
Qed.
Lemma blk_DCT1a_r1 : forall SV m ob dist fo0 i rem regs, rem = 1 ->
  KC regs -> MEMIa (SVcopy ZP SV) m ob ->
  getr regs 17 = zw (P0 + fo0) -> getr regs 18 = zw (P0 + fo0 - dist) -> getr regs 13 = zw (- dist) ->
  getr regs 29 = zw i -> getr regs 8 = zw rem -> getr regs 28 = zw (shadow_of (ZP + 8)) -> getr regs 30 = zw (ZP + 8) ->
  0 <= rem <= 2 -> 1 <= dist <= fo0 -> dist < 2 ^ 17 -> 0 <= i < 2 ^ 31 -> fo0 + i + rem <= ON ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom)
                 (mkst R (if rem =? 2 then ((waddr! (AddrA.f_inflate_fast + 0x820)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word)) m' s6a_rom)
   /\ KC R /\ MEMIa (SVcopy ZP SV) m' (cblit (is_window s) (FOut (fo0 + i - dist)) ob (fo0 + i) (if rem =? 2 then 1%nat else Z.to_nat rem))
   /\ (rem <> 2 -> KRa R /\ getr R 17 = zw (P0 + (fo0 + i + rem)))
   /\ (rem = 2 -> getr R 6 = zw (P0 + fo0 - dist + i) /\ getr R 11 = zw (P0 + fo0 + i) /\ getr R 18 = zw (shadow_of ZP)
                  /\ getr R 17 = zw (P0 + fo0) /\ getr R 13 = zw (- dist) /\ getr R 29 = zw i /\ getr R 8 = zw 2
                  /\ getr R 28 = zw (shadow_of (ZP + 8)) /\ getr R 30 = zw (ZP + 8))
   /\ (forall q, reg_in q [6; 7; 8; 10; 11; 15; 16; 17; 18; 28; 29; 30]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob dist fo0 i rem regs HrC HK HM H17 H18 H13 H29 H8 H28 H30 Hrem Hd Hd17 Hi Hfo.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy0 SV)) as S0. unfold cell in S0.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy24 SV)) as S24. unfold cell in S24.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy56 SV)) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy48 SV)) as S48. unfold cell in S48.
  rewrite Z.add_0_r in S0.
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0. pose proof (sh_lt63 (ZP + 8) ltac:(lia)) as Hsh8.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32.
  pose proof (MEMI_map_P _ m ob HM) as WP. pose proof Hd_spP as HdspP. unfold sep in HdspP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (Z.eq_dec rem 0) as [R0|R0].
  - exfalso; lia.
  - set (fr := FOut (fo0 + i - dist)).
    pose proof (fval_byte C _ m ob (fo0 + i) fr HM ltac:(subst fr; cbn; lia) ltac:(lia)) as [Fv0 Fv1].
    pose proof (MEMI_cp1 C _ m ob (fo0 + i) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
    shf (SVcopy ZP SV) m ob HM. specialize (ShP ltac:(lia)). clear_layout.
    destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 - dist + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
    destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
    destruct (Z.eq_dec rem 1) as [R1|R1].
    + subst rem.
      destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
        slow1 (P0 + fo0 - dist + i) k1 E1 Ha1; slow1 (P0 + fo0 + i) k2 E2 Ha2.
        (*      (           ): the run on each of the 4 goals of the line above, each in its own sentences, last first *)
        4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 40%nat ([false] ++ d1 ++ d2 ++ [true])
          [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 41%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
          [(17, EVar 32%nat); (18, EVar 33%nat); (13, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat); (8, ELit 1); (28, EVar 36%nat); (30, EVar 37%nat);
           (2, EVar 38%nat); (9, ELit 2147450880); (31, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 8); (40%nat, 8); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 2^63); (45%nat, 256)] NoRegions
          [P0 + fo0; P0 + fo0 - dist; dist; i; shadow_of (ZP + 8); ZP + 8; sp; k1; k2; ZP + 32; shadow_of ZP; ZP + 24;
           shadow_of (ZP + 32); fval (is_window s) ob fr] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom) R HR Hfr Hms).
        (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 28, ob_sc - goals) *)
        8: ob_sok.
        7: ob_fb.
        6: ob_vb_a.
        33: ob_vb_b. 32: ob_vb_b. 31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b.
        5: ob_pins.
        4: ob_sc.
        3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 40%nat ([false] ++ d1 ++ d2 ++ [true])
          [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 41%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
          [(17, EVar 32%nat); (18, EVar 33%nat); (13, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat); (8, ELit 1); (28, EVar 36%nat); (30, EVar 37%nat);
           (2, EVar 38%nat); (9, ELit 2147450880); (31, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 8); (40%nat, 8); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 2^63); (45%nat, 256)] NoRegions
          [P0 + fo0; P0 + fo0 - dist; dist; i; shadow_of (ZP + 8); ZP + 8; sp; k1; k2; ZP + 32; shadow_of ZP; ZP + 24;
           shadow_of (ZP + 32); fval (is_window s) ob fr] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom) R HR Hfr Hms).
        (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 28, ob_sc - goals) *)
        7: ob_sok.
        6: ob_fb.
        5: ob_vb_a.
        32: ob_vb_b. 31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b.
        4: ob_pins.
        3: ob_sc.
        2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 40%nat ([false] ++ d1 ++ d2 ++ [true])
          [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 41%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
          [(17, EVar 32%nat); (18, EVar 33%nat); (13, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat); (8, ELit 1); (28, EVar 36%nat); (30, EVar 37%nat);
           (2, EVar 38%nat); (9, ELit 2147450880); (31, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 8); (40%nat, 8); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 2^63); (45%nat, 256)] NoRegions
          [P0 + fo0; P0 + fo0 - dist; dist; i; shadow_of (ZP + 8); ZP + 8; sp; k1; k2; ZP + 32; shadow_of ZP; ZP + 24;
           shadow_of (ZP + 32); fval (is_window s) ob fr] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom) R HR Hfr Hms).
        (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 28, ob_sc - goals) *)
        6: ob_sok.
        5: ob_fb.
        4: ob_vb_a.
        31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b.
        3: ob_pins.
        2: ob_sc.
        1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 40%nat ([false] ++ d1 ++ d2 ++ [true])
          [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 45%nat); RVal (EVar 42%nat); RVal (EVar 41%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
          [(17, EVar 32%nat); (18, EVar 33%nat); (13, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat); (8, ELit 1); (28, EVar 36%nat); (30, EVar 37%nat);
           (2, EVar 38%nat); (9, ELit 2147450880); (31, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 8); (40%nat, 8); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 2^63); (44%nat, 2^63); (45%nat, 256)] NoRegions
          [P0 + fo0; P0 + fo0 - dist; dist; i; shadow_of (ZP + 8); ZP + 8; sp; k1; k2; ZP + 32; shadow_of ZP; ZP + 24;
           shadow_of (ZP + 32); fval (is_window s) ob fr] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom) R HR Hfr Hms).
        (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 28, ob_sc - goals) *)
        5: ob_sok.
        4: ob_fb.
        3: ob_vb_a.
        30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
        2: ob_pins.
        1: ob_sc.
      (*      (           ): the 4 all: sentences here, one goal per sentence (16 goals, last first) *)
      16: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      15: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      14: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      13: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      12: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      11: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      10: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      9: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      8: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      7: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      6: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      5: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      4: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      3: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      2: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      1: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DCT1A-LEFT-1" G end.
      all: replace (P0 + fo0 + i) with (P0 + (fo0 + i)) in Hms by lia.
      all: exists R; eexists; split; [exact Hms|]. all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      all: split; [cbn [Z.to_nat Pos.to_nat cblit]; exact HM1|].
      all: split; [intros _; split;
            [ apply KCa_KREGSa; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity | | | | | | ];
              lazymatch goal with |- getr _ ?q = _ => let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; reflexivity end
            | symex_reg HR (17%bv : reg) as A17; rewrite A17; f_equal; post_bnd ] |].
      all: split; [intros Hc; discriminate Hc|]. all: fr_weak Hfr.
    + exfalso; lia.
Qed.
Lemma blk_DCT1a_r2 : forall SV m ob dist fo0 i rem regs, rem <> 0 -> rem <> 1 ->
  KC regs -> MEMIa (SVcopy ZP SV) m ob ->
  getr regs 17 = zw (P0 + fo0) -> getr regs 18 = zw (P0 + fo0 - dist) -> getr regs 13 = zw (- dist) ->
  getr regs 29 = zw i -> getr regs 8 = zw rem -> getr regs 28 = zw (shadow_of (ZP + 8)) -> getr regs 30 = zw (ZP + 8) ->
  0 <= rem <= 2 -> 1 <= dist <= fo0 -> dist < 2 ^ 17 -> 0 <= i < 2 ^ 31 -> fo0 + i + rem <= ON ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom)
                 (mkst R (if rem =? 2 then ((waddr! (AddrA.f_inflate_fast + 0x820)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word)) m' s6a_rom)
   /\ KC R /\ MEMIa (SVcopy ZP SV) m' (cblit (is_window s) (FOut (fo0 + i - dist)) ob (fo0 + i) (if rem =? 2 then 1%nat else Z.to_nat rem))
   /\ (rem <> 2 -> KRa R /\ getr R 17 = zw (P0 + (fo0 + i + rem)))
   /\ (rem = 2 -> getr R 6 = zw (P0 + fo0 - dist + i) /\ getr R 11 = zw (P0 + fo0 + i) /\ getr R 18 = zw (shadow_of ZP)
                  /\ getr R 17 = zw (P0 + fo0) /\ getr R 13 = zw (- dist) /\ getr R 29 = zw i /\ getr R 8 = zw 2
                  /\ getr R 28 = zw (shadow_of (ZP + 8)) /\ getr R 30 = zw (ZP + 8))
   /\ (forall q, reg_in q [6; 7; 8; 10; 11; 15; 16; 17; 18; 28; 29; 30]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob dist fo0 i rem regs HrC0 HrC1 HK HM H17 H18 H13 H29 H8 H28 H30 Hrem Hd Hd17 Hi Hfo.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy0 SV)) as S0. unfold cell in S0.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy24 SV)) as S24. unfold cell in S24.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy56 SV)) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy48 SV)) as S48. unfold cell in S48.
  rewrite Z.add_0_r in S0.
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0. pose proof (sh_lt63 (ZP + 8) ltac:(lia)) as Hsh8.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32.
  pose proof (MEMI_map_P _ m ob HM) as WP. pose proof Hd_spP as HdspP. unfold sep in HdspP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  destruct (Z.eq_dec rem 0) as [R0|R0].
  - exfalso; lia.
  - set (fr := FOut (fo0 + i - dist)).
    pose proof (fval_byte C _ m ob (fo0 + i) fr HM ltac:(subst fr; cbn; lia) ltac:(lia)) as [Fv0 Fv1].
    pose proof (MEMI_cp1 C _ m ob (fo0 + i) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
    shf (SVcopy ZP SV) m ob HM. specialize (ShP ltac:(lia)). clear_layout.
    destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 - dist + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
    destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
    destruct (Z.eq_dec rem 1) as [R1|R1].
    + exfalso; lia.
    + assert (R2 : rem = 2) by lia. subst rem.
      destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
        slow1 (P0 + fo0 - dist + i) k1 E1 Ha1; slow1 (P0 + fo0 + i) k2 E2 Ha2.
        (*      (           ): the run on each of the 4 goals of the line above, each in its own sentences, last first *)
        4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 40%nat ([false] ++ d1 ++ d2 ++ [false])
          [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)]
          [(17, EVar 32%nat); (18, EVar 33%nat); (13, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat); (8, ELit 2); (28, EVar 36%nat); (30, EVar 37%nat);
           (2, EVar 38%nat); (9, ELit 2147450880); (31, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 8); (40%nat, 8); (41%nat, 2^63); (42%nat, 256)] NoRegions
          [P0 + fo0; P0 + fo0 - dist; dist; i; shadow_of (ZP + 8); ZP + 8; sp; k1; k2; shadow_of ZP; fval (is_window s) ob fr] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom) R HR Hfr Hms).
        (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 22, ob_sc - goals) *)
        8: ob_sok.
        7: ob_fb.
        6: ob_vb_a.
        27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b.
        5: ob_pins.
        4: ob_sc.
        3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 40%nat ([false] ++ d1 ++ d2 ++ [false])
          [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)]
          [(17, EVar 32%nat); (18, EVar 33%nat); (13, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat); (8, ELit 2); (28, EVar 36%nat); (30, EVar 37%nat);
           (2, EVar 38%nat); (9, ELit 2147450880); (31, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 8); (40%nat, 8); (41%nat, 2^63); (42%nat, 256)] NoRegions
          [P0 + fo0; P0 + fo0 - dist; dist; i; shadow_of (ZP + 8); ZP + 8; sp; k1; k2; shadow_of ZP; fval (is_window s) ob fr] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom) R HR Hfr Hms).
        (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 22, ob_sc - goals) *)
        7: ob_sok.
        6: ob_fb.
        5: ob_vb_a.
        26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b.
        4: ob_pins.
        3: ob_sc.
        2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 40%nat ([false] ++ d1 ++ d2 ++ [false])
          [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)]
          [(17, EVar 32%nat); (18, EVar 33%nat); (13, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat); (8, ELit 2); (28, EVar 36%nat); (30, EVar 37%nat);
           (2, EVar 38%nat); (9, ELit 2147450880); (31, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 8); (40%nat, 8); (41%nat, 2^63); (42%nat, 256)] NoRegions
          [P0 + fo0; P0 + fo0 - dist; dist; i; shadow_of (ZP + 8); ZP + 8; sp; k1; k2; shadow_of ZP; fval (is_window s) ob fr] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom) R HR Hfr Hms).
        (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 22, ob_sc - goals) *)
        6: ob_sok.
        5: ob_fb.
        4: ob_vb_a.
        25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b.
        3: ob_pins.
        2: ob_sc.
        1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
        symex_open s6a_segs fastCa 40%nat ([false] ++ d1 ++ d2 ++ [false])
          [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 42%nat); RVal (EVar 41%nat)]
          [(17, EVar 32%nat); (18, EVar 33%nat); (13, ESub (ELit 0) (EVar 34%nat)); (29, EVar 35%nat); (8, ELit 2); (28, EVar 36%nat); (30, EVar 37%nat);
           (2, EVar 38%nat); (9, ELit 2147450880); (31, ELit 2)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^17); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^63); (38%nat, 2^63);
           (39%nat, 8); (40%nat, 8); (41%nat, 2^63); (42%nat, 256)] NoRegions
          [P0 + fo0; P0 + fo0 - dist; dist; i; shadow_of (ZP + 8); ZP + 8; sp; k1; k2; shadow_of ZP; fval (is_window s) ob fr] NoVals F0 F0'
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom) R HR Hfr Hms).
        (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 22, ob_sc - goals) *)
        5: ob_sok.
        4: ob_fb.
        3: ob_vb_a.
        24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
        2: ob_pins.
        1: ob_sc.
      (*      (           ): the 4 all: sentences here, one goal per sentence (16 goals, last first) *)
      16: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      15: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      14: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      13: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      12: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      11: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      10: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      9: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      8: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      7: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      6: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      5: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      4: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      3: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      2: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      1: (try side); (try (eapply (src_read C _ m ob (fo0 + i) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DCT1A-LEFT-2" G end.
      all: replace (P0 + fo0 + i) with (P0 + (fo0 + i)) in Hms by lia.
      all: exists R; eexists; split; [exact Hms|]. all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      all: split; [cbn [Z.to_nat Pos.to_nat cblit]; exact HM1|].
      all: split; [intros Hc; contradiction Hc; reflexivity|].
      all: split; [intros _;
            repeat match goal with
              | |- getr _ ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; post_bnd|]
              | |- getr _ ?q = _ => let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; post_bnd
              end|].
      all: fr_weak Hfr.
Qed.
Lemma blk_DCT1a : forall SV m ob dist fo0 i rem regs,
  KC regs -> MEMIa (SVcopy ZP SV) m ob ->
  getr regs 17 = zw (P0 + fo0) -> getr regs 18 = zw (P0 + fo0 - dist) -> getr regs 13 = zw (- dist) ->
  getr regs 29 = zw i -> getr regs 8 = zw rem -> getr regs 28 = zw (shadow_of (ZP + 8)) -> getr regs 30 = zw (ZP + 8) ->
  0 <= rem <= 2 -> 1 <= dist <= fo0 -> dist < 2 ^ 17 -> 0 <= i < 2 ^ 31 -> fo0 + i + rem <= ON ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x7dc)) : word) m s6a_rom)
                 (mkst R (if rem =? 2 then ((waddr! (AddrA.f_inflate_fast + 0x820)) : word) else ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word)) m' s6a_rom)
   /\ KC R /\ MEMIa (SVcopy ZP SV) m' (cblit (is_window s) (FOut (fo0 + i - dist)) ob (fo0 + i) (if rem =? 2 then 1%nat else Z.to_nat rem))
   /\ (rem <> 2 -> KRa R /\ getr R 17 = zw (P0 + (fo0 + i + rem)))
   /\ (rem = 2 -> getr R 6 = zw (P0 + fo0 - dist + i) /\ getr R 11 = zw (P0 + fo0 + i) /\ getr R 18 = zw (shadow_of ZP)
                  /\ getr R 17 = zw (P0 + fo0) /\ getr R 13 = zw (- dist) /\ getr R 29 = zw i /\ getr R 8 = zw 2
                  /\ getr R 28 = zw (shadow_of (ZP + 8)) /\ getr R 30 = zw (ZP + 8))
   /\ (forall q, reg_in q [6; 7; 8; 10; 11; 15; 16; 17; 18; 28; 29; 30]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob dist fo0 i rem regs.
  destruct (Z.eq_dec rem 0) as [Q0|Q0]; [exact (blk_DCT1a_r0 SV m ob dist fo0 i rem regs Q0)|].
  destruct (Z.eq_dec rem 1) as [Q1|Q1]; [exact (blk_DCT1a_r1 SV m ob dist fo0 i rem regs Q1)|].
  exact (blk_DCT1a_r2 SV m ob dist fo0 i rem regs Q0 Q1).
Qed.

(** DCT2: +0x820 .. +0x3b8, the tail's second byte, then the reloads (KREGSa again) *)
Lemma blk_DCT2a : forall SV m ob dist fo0 i regs,
  KC regs -> MEMIa (SVcopy ZP SV) m ob ->
  getr regs 6 = zw (P0 + fo0 - dist + i) -> getr regs 11 = zw (P0 + fo0 + i) -> getr regs 18 = zw (shadow_of ZP) ->
  getr regs 17 = zw (P0 + fo0) -> getr regs 13 = zw (- dist) -> getr regs 29 = zw i ->
  getr regs 28 = zw (shadow_of (ZP + 8)) -> getr regs 30 = zw (ZP + 8) ->
  1 <= dist <= fo0 -> dist < 2 ^ 17 -> 0 <= i < 2 ^ 31 -> fo0 + i + 2 <= ON ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x820)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0x3b8)) : word) m' s6a_rom)
   /\ KRa R /\ MEMIa (SVcopy ZP SV) m' (arr_set ob (fo0 + i + 1) (fval (is_window s) ob (FOut (fo0 + i + 1 - dist))))
   /\ getr R 17 = zw (P0 + (fo0 + i + 2))
   /\ (forall q, reg_in q [6; 7; 8; 10; 13; 15; 17; 28; 29; 30]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob dist fo0 i regs HK HM H6 H11 H18 H17 H13 H29 H28 H30 Hd Hd17 Hi Hfo.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy0 SV)) as S0. unfold cell in S0.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy56 SV)) as S56. unfold cell in S56.
  pose proof (fcells_get s6a_segs sp m _ _ _ _ (MEMI_saved _ m ob HM) (in_SVcopy48 SV)) as S48. unfold cell in S48.
  rewrite Z.add_0_r in S0.
  pose proof (sh_lt63 ZP ltac:(lia)) as Hsh0. pose proof (sh_lt63 (ZP + 8) ltac:(lia)) as Hsh8.
  pose proof (sh_lt63 (ZP + 32) ltac:(lia)) as Hsh32.
  set (fr := FOut (fo0 + i + 1 - dist)).
  pose proof (fval_byte C _ m ob (fo0 + i + 1) fr HM ltac:(subst fr; cbn; lia) ltac:(lia)) as [Fv0 Fv1].
  pose proof (MEMI_cp1 C _ m ob (fo0 + i + 1) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  pose proof (MEMI_map_P _ m ob HM) as WP. pose proof Hd_spP as HdspP. unfold sep in HdspP.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf (SVcopy ZP SV) m ob HM. specialize (ShP ltac:(lia)). clear_layout.
  destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 - dist + i + 1) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (sh_byte s6a_segs m P0 ON (P0 + fo0 + i + 1) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (P0 + fo0 - dist + i + 1) k1 E1 Ha1; slow1 (P0 + fo0 + i + 1) k2 E2 Ha2.
    (*      (           ): the run on each of the 4 goals of the line above, each in its own sentences, last first *)
    4: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 40%nat (d1 ++ d2)
      [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
      [(6, EVar 32%nat); (11, EVar 33%nat); (18, EVar 34%nat); (17, EVar 35%nat); (13, ESub (ELit 0) (EVar 36%nat)); (29, EVar 37%nat);
       (28, EVar 38%nat); (30, EVar 39%nat); (2, EVar 40%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^17); (37%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63);
       (40%nat, 2^63); (41%nat, 8); (42%nat, 8); (43%nat, 256); (44%nat, 2^63); (45%nat, 2^63); (46%nat, 2^63)] NoRegions
      [P0 + fo0 - dist + i; P0 + fo0 + i; shadow_of ZP; P0 + fo0; dist; i; shadow_of (ZP + 8); ZP + 8; sp;
       k1; k2; fval (is_window s) ob fr; ZP + 24; shadow_of (ZP + 32); ZP + 32] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x820)) : word) m s6a_rom) R HR Hfr Hms).
    (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 30, ob_sc - goals) *)
    8: ob_sok.
    7: ob_fb.
    6: ob_vb_a.
    35: ob_vb_b. 34: ob_vb_b. 33: ob_vb_b. 32: ob_vb_b. 31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b.
    5: ob_pins.
    4: ob_sc.
    3: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 40%nat (d1 ++ d2)
      [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
      [(6, EVar 32%nat); (11, EVar 33%nat); (18, EVar 34%nat); (17, EVar 35%nat); (13, ESub (ELit 0) (EVar 36%nat)); (29, EVar 37%nat);
       (28, EVar 38%nat); (30, EVar 39%nat); (2, EVar 40%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^17); (37%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63);
       (40%nat, 2^63); (41%nat, 8); (42%nat, 8); (43%nat, 256); (44%nat, 2^63); (45%nat, 2^63); (46%nat, 2^63)] NoRegions
      [P0 + fo0 - dist + i; P0 + fo0 + i; shadow_of ZP; P0 + fo0; dist; i; shadow_of (ZP + 8); ZP + 8; sp;
       k1; k2; fval (is_window s) ob fr; ZP + 24; shadow_of (ZP + 32); ZP + 32] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x820)) : word) m s6a_rom) R HR Hfr Hms).
    (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 30, ob_sc - goals) *)
    7: ob_sok.
    6: ob_fb.
    5: ob_vb_a.
    34: ob_vb_b. 33: ob_vb_b. 32: ob_vb_b. 31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b.
    4: ob_pins.
    3: ob_sc.
    2: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 40%nat (d1 ++ d2)
      [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
      [(6, EVar 32%nat); (11, EVar 33%nat); (18, EVar 34%nat); (17, EVar 35%nat); (13, ESub (ELit 0) (EVar 36%nat)); (29, EVar 37%nat);
       (28, EVar 38%nat); (30, EVar 39%nat); (2, EVar 40%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^17); (37%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63);
       (40%nat, 2^63); (41%nat, 8); (42%nat, 8); (43%nat, 256); (44%nat, 2^63); (45%nat, 2^63); (46%nat, 2^63)] NoRegions
      [P0 + fo0 - dist + i; P0 + fo0 + i; shadow_of ZP; P0 + fo0; dist; i; shadow_of (ZP + 8); ZP + 8; sp;
       k1; k2; fval (is_window s) ob fr; ZP + 24; shadow_of (ZP + 32); ZP + 32] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x820)) : word) m s6a_rom) R HR Hfr Hms).
    (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 30, ob_sc - goals) *)
    6: ob_sok.
    5: ob_fb.
    4: ob_vb_a.
    33: ob_vb_b. 32: ob_vb_b. 31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b.
    3: ob_pins.
    2: ob_sc.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    symex_open s6a_segs fastCa 40%nat (d1 ++ d2)
      [RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat)]
      [(6, EVar 32%nat); (11, EVar 33%nat); (18, EVar 34%nat); (17, EVar 35%nat); (13, ESub (ELit 0) (EVar 36%nat)); (29, EVar 37%nat);
       (28, EVar 38%nat); (30, EVar 39%nat); (2, EVar 40%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^17); (37%nat, 2^31); (38%nat, 2^63); (39%nat, 2^63);
       (40%nat, 2^63); (41%nat, 8); (42%nat, 8); (43%nat, 256); (44%nat, 2^63); (45%nat, 2^63); (46%nat, 2^63)] NoRegions
      [P0 + fo0 - dist + i; P0 + fo0 + i; shadow_of ZP; P0 + fo0; dist; i; shadow_of (ZP + 8); ZP + 8; sp;
       k1; k2; fval (is_window s) ob fr; ZP + 24; shadow_of (ZP + 32); ZP + 32] NoVals F0 F0'
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x820)) : word) m s6a_rom) R HR Hfr Hms).
    (*      (           ): the assertions one goal per sentence (ob_sok -, ob_vb 30, ob_sc - goals) *)
    5: ob_sok.
    4: ob_fb.
    3: ob_vb_a.
    32: ob_vb_b. 31: ob_vb_b. 30: ob_vb_b. 29: ob_vb_b. 28: ob_vb_b. 27: ob_vb_b. 26: ob_vb_b. 25: ob_vb_b. 24: ob_vb_b. 23: ob_vb_b. 22: ob_vb_b. 21: ob_vb_b. 20: ob_vb_b. 19: ob_vb_b. 18: ob_vb_b. 17: ob_vb_b. 16: ob_vb_b. 15: ob_vb_b. 14: ob_vb_b. 13: ob_vb_b. 12: ob_vb_b. 11: ob_vb_b. 10: ob_vb_b. 9: ob_vb_b. 8: ob_vb_b. 7: ob_vb_b. 6: ob_vb_b. 5: ob_vb_b. 4: ob_vb_b. 3: ob_vb_b.
    2: ob_pins.
    1: ob_sc.
  (*      (           ): the 4 all: sentences here, one goal per sentence (16 goals, last first) *)
  16: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  15: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  14: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  13: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  12: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  11: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  10: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  9: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  8: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  7: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  6: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  5: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  4: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  3: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  2: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  1: (try side); (try (eapply (src_read C _ m ob (fo0 + i + 1) fr); [exact HM | subst fr; cbn; lia | lia | subst fr; cbn [faddr]; post_bnd])); (try post_bnd); (guards).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DCT2A-LEFT" G end.
  all: replace (P0 + fo0 + i + 1) with (P0 + (fo0 + i + 1)) in Hms by lia.
  all: exists R; eexists; split; [exact Hms|].
  all: split; [ apply KCa_KREGSa; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity | | | | | | ];
                lazymatch goal with |- getr _ ?q = _ => let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; first [reflexivity | f_equal; post_bnd] end |].
  all: split; [exact HM1|].
  all: split; [symex_reg HR (17%bv : reg) as A17; rewrite A17; f_equal; post_bnd|].
  all: fr_weak Hfr.
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
