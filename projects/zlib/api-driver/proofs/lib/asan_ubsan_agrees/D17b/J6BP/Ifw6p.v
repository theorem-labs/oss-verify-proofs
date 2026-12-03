(*         (ZIB_P P-IFW): J6P/If6_6p's inner sections over IfwCtxp.iff_pre_w (the state's strm and next fields free) at any fixed tables LFX / DFX: J6B/Ifw6's construction (          's           +              ) on P (            ).  Top-level definitions stay J6P's. *)
(*         TRIAL            (ZI_INFLATE_P converter route): J6S/If6_6 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastModel InffastCtx InffastSafe IfSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IfSpec6p If6_1p If6_2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import If6_6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IfwCtxp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import Ifw1p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import Ifw2p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import Ifw3p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import Ifw4p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import Ifw5p.
Import ListNotations.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {LFX DFX : Z}.
Variable C : iff_pre_w DPImg.psegs LFX DFX ROD6P_LO ROD6P_HI IMG6P_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFX DFX S (is_lencode s)).
Local Notation DC := (codeptr_addr LFX DFX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Local Notation KR := (@KREGS6p sp ZP S I0 P0 WB X (is_lenbits s) (is_distbits s) LC DC).
Local Notation MEMI := (@MEMINV DPImg.psegs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrP.img_hi <= sp := proj1 (ifp_sp C).   (* [comment removed for export] *) Let Hsp1 : sp + 112 < 2 ^ 63 := proj2 (ifp_sp C).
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
Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.
(* [comment removed for export] *)
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma blk_LATCH : forall m fin fout regs,
  KR regs -> getr regs 13 = zw (I0 + fin) -> getr regs 14 = zw (P0 + fout) -> 0 <= fin <= IN -> 0 <= fout <= ON ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m s6p_rom)
              (mkst R (if (fin <? x_last X) && (fout <? x_end X) then ((waddr! (AddrP.f_inflate_fast + 0xe8)) : word) else ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word)) m s6p_rom)
   /\ KR R /\ (forall r, getr R r = getr regs r).
Proof.
  intros m fin fout regs HK H13 H14 Hfin Hfout. pose proof HK as HK'.
  destruct HK as (K2 & K10 & K12 & K15 & K16 & K20 & K29 & K30 & K31 & K8 & K9 & K18 & K22 & K23 & K19 & K24 & K5 & K6 & K28).
  clear_layout.
  destruct (Z.ltb_spec fin (x_last X)) as [H1|H1]; cbn [andb].
  - destruct (Z.ltb_spec fout (x_end X)) as [H2'|H2'].
    + symex DPImg.psegs fastC6p 4%nat [false; true] NoReads
        [(13, EAdd (EVar 32%nat) (EVar 33%nat)); (14, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EAdd (EVar 32%nat) (EVar 36%nat)); (16, EAdd (EVar 34%nat) (EVar 37%nat))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^64); (37%nat, 2^64)] NoRegions
        [I0; fin; P0; fout; x_last X; x_end X] NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m s6p_rom) R HR Hfr Hms.
      all: try side. all: try brc.
      exists R. split; [exact Hms|]. split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity | intros r0; apply Hfr; reflexivity].
    + symex DPImg.psegs fastC6p 4%nat [false; false] NoReads
        [(13, EAdd (EVar 32%nat) (EVar 33%nat)); (14, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EAdd (EVar 32%nat) (EVar 36%nat)); (16, EAdd (EVar 34%nat) (EVar 37%nat))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^64); (37%nat, 2^64)] NoRegions
        [I0; fin; P0; fout; x_last X; x_end X] NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m s6p_rom) R HR Hfr Hms.
      all: try side. all: try brc.
      exists R. split; [exact Hms|]. split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity | intros r0; apply Hfr; reflexivity].
  - symex DPImg.psegs fastC6p 4%nat [true] NoReads
      [(13, EAdd (EVar 32%nat) (EVar 33%nat)); (14, EAdd (EVar 34%nat) (EVar 35%nat)); (15, EAdd (EVar 32%nat) (EVar 36%nat)); (16, EAdd (EVar 34%nat) (EVar 37%nat))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^64); (37%nat, 2^64)] NoRegions
      [I0; fin; P0; fout; x_last X; x_end X] NoVals F0 F0' (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x188)) : word) m s6p_rom) R HR Hfr Hms.
    all: try side. all: try brc.
    exists R. split; [exact Hms|]. split; [eapply KREGS6P_frame; [ | exact HK' | exact Hfr]; reflexivity | intros r0; apply Hfr; reflexivity].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(*          (    , proof only, statements unchanged;                       OPEN-ASSERT SPLIT,                ): blk_EXIT's
   one symex sentence (ENGINE 4.0-4.6 s u) becomes symex_open + one sentence per side-condition assertion. The block below
   is Ifw1p's (                  l.173-258,               's copy of          's design), word for word. *)
(*      (              , G05 help:          's design for the J6B twin Ifw1,                                       ,
   copied word for word): SymEx2Tac.symex with its five side-condition assertions left OPEN as goals 1-5 (scs, pins, vb,
   fb, sok); the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics
   symex runs in those assert branches, word for word; a caller proves them in separate sentences, last goal first. The
   engine is unchanged. *)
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
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.

Definition exit_rds : list (option expr) :=
  [RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat);
   RVal (EVar 50%nat); RVal (EVar 51%nat); RVal (EVar 52%nat); RVal (EVar 53%nat); RVal (EVar 54%nat); RVal (EVar 55%nat)].

Lemma blk_EXIT : forall regs0 regs m fin fout hold bits,
  getr regs 2 = zw sp -> getr regs 10 = zw ZP -> getr regs 12 = zw S -> getr regs 15 = zw (I0 + x_last X) -> getr regs 16 = zw (P0 + x_end X) ->
  fcells DPImg.psegs sp m (SAVED6p regs0 X) ->
  (forall x : word, sp <= bv_unsigned x < sp + 112 -> m x <> None) ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 112 -> m x <> None) ->
  (forall x : word, S <= bv_unsigned x < S + 7176 -> m x <> None) ->
  getr regs0 1 = ra ->
  getr regs 13 = zw (I0 + fin) -> getr regs 14 = zw (P0 + fout) -> getr regs 11 = zw hold -> getr regs 17 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 0 <= fin <= IN -> bits / 8 <= fin -> 0 <= fout <= ON ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) m s6p_rom)
              (mkst R ra (exit_mem6p m ZP S I0 P0 (x_last X) (x_end X) fin fout hold bits) s6p_rom)
   /\ getr R 2 = zw (sp + 112)
   /\ (forall k : reg, In k [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr R k = getr regs0 k)
   /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
   /\ 0 <= hold mod 2 ^ (bits mod 8) < 2 ^ (bits mod 8).
Proof.
  intros regs0 regs m fin fout hold bits K2 K10 K12 K15 K16 HS Wsp WZ WS H1 H13 H14 H11 H17 Hbits Hhold Hfin Hfinlen Hfout.
  assert (Hu : forall k, 0 <= bv_unsigned (getr regs0 k) < 2 ^ 64) by (intros k; apply (u64_range (getr regs0 k))).
  pose proof (Hu 1%bv) as U1. pose proof (Hu 8%bv) as U8. pose proof (Hu 9%bv) as U9. pose proof (Hu 18%bv) as U18. pose proof (Hu 19%bv) as U19.
  pose proof (Hu 20%bv) as U20. pose proof (Hu 21%bv) as U21. pose proof (Hu 22%bv) as U22. pose proof (Hu 23%bv) as U23.
  pose proof (Hu 24%bv) as U24. pose proof (Hu 25%bv) as U25. pose proof (Hu 26%bv) as U26. pose proof (Hu 27%bv) as U27. clear Hu.
  unfold SAVED6p in HS. cbv beta zeta in HS.
  apply fcells_cons_inv in HS as [S104 HS]. apply fcells_cons_inv in HS as [S96 HS]. apply fcells_cons_inv in HS as [S88 HS].
  apply fcells_cons_inv in HS as [S80 HS]. apply fcells_cons_inv in HS as [S72 HS]. apply fcells_cons_inv in HS as [S64 HS].
  apply fcells_cons_inv in HS as [S56 HS]. apply fcells_cons_inv in HS as [S48 HS]. apply fcells_cons_inv in HS as [S40 HS].
  apply fcells_cons_inv in HS as [S32 HS]. apply fcells_cons_inv in HS as [S24 HS]. apply fcells_cons_inv in HS as [S16 HS].
  apply fcells_cons_inv in HS as [S8 _].
  unfold cell in S104, S96, S88, S80, S72, S64, S56, S48, S40, S32, S24, S16, S8.
  pose proof (Z.mod_pos_bound bits 8 ltac:(lia)) as Hb8.
  pose proof (Z.pow_pos_nonneg 2 (bits mod 8) ltac:(lia) ltac:(lia)) as Hp0.
  pose proof (Z.pow_le_mono_r 2 (bits mod 8) 7 ltac:(lia) ltac:(lia)) as Hp7. change (2 ^ 7) with 128 in Hp7.
  pose proof (Z.mod_pos_bound hold (2 ^ (bits mod 8)) Hp0) as Hhm.
  assert (Hlen : 0 <= bits / 8 < 8) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (NM : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) (bits mod 8)) (-1)) = hold mod 2 ^ (bits mod 8)).
  { rewrite Z.land_comm. apply negmask_land; lia. }
  pose proof Hd_spZ as HdspZ. pose proof Hd_spS as HdspS. pose proof Hd_ZS as HdZS. clear_layout.
  symex_open DPImg.psegs (CFG [] [] [EVar 43%nat] [] []) 50%nat NoDirs exit_rds   (*           was symex *)
    [(17, EVar 32%nat); (13, EAdd (EVar 33%nat) (EVar 34%nat)); (14, EAdd (EVar 35%nat) (EVar 36%nat)); (11, EVar 37%nat);
     (15, EAdd (EVar 33%nat) (EVar 38%nat)); (16, EAdd (EVar 35%nat) (EVar 39%nat)); (10, EVar 40%nat); (12, EVar 41%nat); (2, EVar 42%nat)]
    [(32%nat, 64); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 2^64); (38%nat, 2^64); (39%nat, 2^64);
     (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63);
     (43%nat, 2^64); (44%nat, 2^64); (45%nat, 2^64); (46%nat, 2^64); (47%nat, 2^64); (48%nat, 2^64); (49%nat, 2^64); (50%nat, 2^64);
     (51%nat, 2^64); (52%nat, 2^64); (53%nat, 2^64); (54%nat, 2^64); (55%nat, 2^64)] NoRegions
    [bits; I0; fin; P0; fout; hold; x_last X; x_end X; ZP; S; sp;
     bv_unsigned (getr regs0 1%bv); bv_unsigned (getr regs0 8%bv); bv_unsigned (getr regs0 9%bv); bv_unsigned (getr regs0 18%bv);
     bv_unsigned (getr regs0 19%bv); bv_unsigned (getr regs0 20%bv); bv_unsigned (getr regs0 21%bv); bv_unsigned (getr regs0 22%bv);
     bv_unsigned (getr regs0 23%bv); bv_unsigned (getr regs0 24%bv); bv_unsigned (getr regs0 25%bv); bv_unsigned (getr regs0 26%bv);
     bv_unsigned (getr regs0 27%bv)] NoVals F0 F0'
    (mkst regs ((waddr! (AddrP.f_inflate_fast + 0x4d0)) : word) m s6p_rom) R HR Hfr Hms.
  (*          (    , as Ifw1p): symex's five assertions, each in its own sentence, last goal first *)
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try side. all: try brc.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT_EXIT" G end.
  rewrite H1 in Hms.
  exists R. split.
  { match type of Hms with msteps _ _ (mkst _ _ ?mm _) => replace (exit_mem6p m ZP S I0 P0 (x_last X) (x_end X) fin fout hold bits) with mm; [exact Hms|] end.
    unfold exit_mem6p. change (2 ^ 3) with 8.
    apply wb_congr; [| apply le_congr; reflexivity].
    apply wb_congr; [| apply le_congr; exact NM].
    apply wb_congr; [| rewrite le4_wrap32; apply le4_eqm; rewrite eqm32_szwrap_add; apply (f_equal (fun z => z mod 2 ^ 32)); lia].
    apply wb_congr; [| reflexivity].
    apply wb_congr; [| rewrite le4_wrap32; apply le4_eqm; rewrite eqm32_szwrap_add; apply (f_equal (fun z => z mod 2 ^ 32)); lia].
    apply wb_congr; [reflexivity | apply le_congr; lia]. }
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
