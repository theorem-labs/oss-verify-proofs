(*            (shared C5               , rules               ):                          ,                 11-15 text                   (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                        (A06 batch             ;          's port         , its namecheck / decscan / hexdec / audit
   v3 / r39scan rc 0):      /      speed edits only, no statement change (                    +               ): the
   frame slots' lias narrowed to the frame bounds (slia) and one sentence per slot; symex ->          's text-local
   symex_open (Ifw1         ,     copy) with the five assertions in their own sentences (ob_sok_b / ob_sc_b in goal
   ranges, last first) and the 47 side goals one per sentence (if1_close); KREGSa one sentence per register. File 134 ->
   54 s u, worst sentence 80.9 -> 2.0 s u (load ~200). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        If6a_1.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*         (ASan (B) re-walk,           ;                 ): the ASan twin of            , inflate_fast's prologue on
   the set-16 dsl ASan image (+0x0 .. the loop head +0x258), with D6A/ShadowSym's shadow checks (15, all on shz0
   ranges: the z_stream and the state block). Map:                        
   - KREGSa: the loop constants. U's KREGS6 plus the shadow base (s1), ZP / S, and the field and shadow pointers that
     the exit writes back through (t2 / t3 / t4 = ZP + 8 / + 32 / + 24; t5 / s0 / s2 = their shadow bytes).
   - VREGSa: in (a4), out (a7), hold (s6), bits (s7).
   - SAVEDa: the 240-byte frame after the prologue: ra / s0..s11 at 232..136 and 13 locals.
   Shadow apartness: DUA/LayoutA.amem_rng for the frame, the z_stream and the state block (                , option (ii)
   with ASan's two windows); LayoutA.shadow_apart_or closes each check's separation goal against the frame stores. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import IfSpec6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition fastCa0 : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrA.f_inflate_fast + 0x258))] [].

Definition KREGSa (sp ZP S I0 P0 : Z) (x : ffx) (LB LC DC : Z) (regs : bvmap 5 word) : Prop :=
  getr regs 2 = zw sp /\ getr regs 9 = zw SHB /\ getr regs 12 = zw ZP /\ getr regs 19 = zw S
  /\ getr regs 27 = zw (I0 + x_last x) /\ getr regs 26 = zw (P0 + x_end x)
  /\ getr regs 25 = zw LC /\ getr regs 24 = zw DC
  /\ getr regs 20 = zw (Z.lxor (zaluw ALU_SLL (-1) LB) (-1)) /\ getr regs 5 = zw (-1) /\ getr regs 31 = zw 2
  /\ getr regs 7 = zw (ZP + 8) /\ getr regs 28 = zw (ZP + 32) /\ getr regs 29 = zw (ZP + 24)
  /\ getr regs 30 = zw (shadow_of (ZP + 8)) /\ getr regs 8 = zw (shadow_of (ZP + 32)) /\ getr regs 18 = zw (shadow_of ZP).

Definition VREGSa (I0 P0 : Z) (f : ffs) (regs : bvmap 5 word) : Prop :=
  getr regs 14 = zw (I0 + f_in f) /\ getr regs 17 = zw (P0 + f_out f) /\ getr regs 22 = zw (f_hold f) /\ getr regs 23 = zw (f_bits f).

Definition SAVEDa (S P0 WB ZP : Z) (regs0 : bvmap 5 word) (x : ffx) : list (Z * nat * Z) :=
  let u := fun k : reg => bv_unsigned (getr regs0 k) in
  [(232, 8%nat, u 1%bv); (224, 8%nat, u 8%bv); (216, 8%nat, u 9%bv); (208, 8%nat, u 18%bv); (200, 8%nat, u 19%bv); (192, 8%nat, u 20%bv);
   (184, 8%nat, u 21%bv); (176, 8%nat, u 22%bv); (168, 8%nat, u 23%bv); (160, 8%nat, u 24%bv); (152, 8%nat, u 25%bv); (144, 8%nat, u 26%bv);
   (136, 8%nat, u 27%bv);
   (128, 8%nat, x_wnext x); (120, 8%nat, shadow_of (ZP + 24)); (112, 8%nat, S + 96); (104, 8%nat, S + 104);
   (96, 8%nat, shadow_of (S + 96)); (88, 8%nat, shadow_of (S + 104)); (80, 8%nat, x_dmask x); (72, 8%nat, P0 + x_beg x);
   (64, 8%nat, S + 7160); (40, 8%nat, WB); (32, 8%nat, x_whave x); (16, 8%nat, x_wsize x); (8, 8%nat, x_wsize x + x_wnext x)].

Lemma SAVEDa_ok : forall S P0 WB ZP regs0 x, SVok (SAVEDa S P0 WB ZP regs0 x).
Proof.
  intros S P0 WB ZP regs0 x e He. unfold SAVEDa in He. cbv beta zeta in He.
  repeat (destruct He as [<-|He]; [cbn; lia|]). destruct He.
Qed.

(* U's If6_1 helpers, image-free *)
Lemma wrap32_eqmod : forall z, wrap32 z = z mod 2 ^ 32.
Proof. intros z. unfold wrap32. change 4294967295 with (Z.ones 32). apply Z.land_ones. lia. Qed.
Lemma negmask_mod64 : forall e, 0 <= e < 32 -> Z.lxor (zaluw ALU_SLL (-1) e) (-1) mod 2 ^ 64 = 2 ^ e - 1.
Proof.
  intros e He. rewrite zaluw_sll_m1 by lia. rewrite Z.lxor_m1_r. unfold Z.lnot, Z.pred.
  pose proof (Z.pow_le_mono_r 2 e 31 ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)).
  change (2 ^ 31) with 2147483648 in *. change (2 ^ 64) with 18446744073709551616 in *.
  Z.to_euclidean_division_equations; lia.
Qed.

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
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrA.img_hi <= sp := proj1 (ifp_sp C).   (* [comment removed for export] *) Let Hsp1 : sp + 240 < 2 ^ 63 := proj2 (ifp_sp C).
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
(* [comment removed for export] *)
Let HalZ : ZP mod 8 = 0 := proj1 (ifp_align C). Let HalS : S mod 8 = 0 := proj2 (ifp_align C).
Let HI17 : 0 < I0 := proj1 (ifp_hi C).   (* [comment removed for export] *)
Let HWpos : 0 < WN -> 0 < WB := proj2 (ifp_hi C).

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
(*      (           ): the frame slots' bounds and apartness need only the frame's own bounds *)
Local Ltac slia := first [ (clear - Hsp0 Hsp1; lia) | lia ].
Local Ltac slot_cell :=
  repeat (first [ apply cell_write_same; rewrite ?length_Z_to_le_bytes; cbn; slia
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [|cbn; slia|cbn; slia|slia|cbn; slia|cbn; slia] ]).

(*      (           ):          's text-local symex_open (Ifw1         ,     copy, word for word) *)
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

(*      (           ): ob_sc in two parts (the Forall split, then each store / read condition) *)
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := symex_cbn; symex_auto.
(*      (           ): one KREGSa register goal *)
Local Ltac kreg HR :=
  lazymatch goal with |- getr _ ?n = _ =>
    let G := fresh "A" in symex_reg HR n as G; rewrite G;
    first [ reflexivity
          | rewrite shadow_of_div; reflexivity
          | f_equal; rewrite <- !Z.add_assoc; reflexivity   (*       x + -k vs x - k under mod, by conversion *)
          | f_equal; mlia
          | rewrite shadow_of_div; f_equal; mlia
          | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Hypothesis HSB : shbase_ok s6a_segs mem.
Hypothesis HZz : shz0 s6a_segs mem ZP 112.
Hypothesis HSz : shz0 s6a_segs mem S 7176.
Hypothesis Hrng_f : amem_rng sp 240.
Hypothesis Hrng_Z : amem_rng ZP 112.
Hypothesis Hrng_S : amem_rng S 7176.

(** a shadow read of a byte in a client range, against a client write range: DUA/LayoutA.shadow_apart_or *)
Local Ltac apart :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + _ <= _ \/ _ <= ?x / 2 ^ 3 + _ =>
      let Qa := fresh "Qa" in
      first [ pose proof (shadow_apart_or ZP 112 sp 240 x Hrng_Z Hrng_f ltac:(lia)) as Qa
            | pose proof (shadow_apart_or S 7176 sp 240 x Hrng_S Hrng_f ltac:(lia)) as Qa ];
      rewrite shadow_of_div in Qa; lia
  end.

Local Notation KRa := (@KREGSa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Notation MEMIa := (@MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
(*      (           ): one side goal left by the assertions, closed by the tactic of the old `all: try ..` chain that
   closes it alone, else by the whole chain *)
Local Ltac if1_close :=
  first [ solve [apart] | solve [sh_rd] | solve [symex_read_auto] | solve [side] | solve [mlia]
        | (try apart; try sh_rd; try symex_read_auto; try side; try mlia) ].

  Lemma if1_savedA :
    forall (regs : bvmap 5 word),
    forall (H10 : getr regs 10 = zw ZP),
    forall (H11 : getr regs 11 = zw (ir_out r)),
    forall (H2 : getr regs 2 = zw (sp + 240)),
    forall (Hir : 0 <= ir_out r < 2 ^ 32),
    forall (Hm : forall x : word, sp <= bv_unsigned x < sp + 240 -> mem x <> None),
    forall (Hgot : rdn s6a_segs mem (zw (0 + AddrA.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)),
    forall (Hvar : rdn s6a_segs mem (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)),
    forall (HZb : ZP + 112 <= 2 ^ 59),
    forall (HSb : S + 7176 <= 2 ^ 59),
    forall (R : bvmap 5 word),
    forall (Hfr :  forall r : reg, reg_in r [2%bv; 5%bv; 6%bv; 7%bv; 8%bv; 9%bv; 10%bv; 11%bv; 12%bv; 13%bv; 14%bv; 15%bv; 16%bv; 17%bv; 18%bv; 19%bv; 20%bv; 21%bv; 22%bv; 23%bv; 24%bv; 25%bv; 26%bv; 27%bv; 28%bv; 29%bv; 30%bv; 31%bv] = false -> getr R r = getr regs r),
    fcells s6a_segs sp (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes mem (zw (sp + 232)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 1)))) (zw (sp + 224)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 8)))) (zw (sp + 216)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 9)))) (zw (sp + 208)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 18)))) (zw (sp + 200)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 19)))) (zw (sp + 192)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 20)))) (zw (sp + 184)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 21)))) (zw (sp + 176)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 22)))) (zw (sp + 168)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 23)))) (zw (sp + 160)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 24)))) (zw (sp + 152)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 25)))) (zw (sp + 144)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 26)))) (zw (sp + 136)) (Z_to_le_bytes 8 (bv_unsigned (getr regs 27)))) (zw (sp + 32)) (Z_to_le_bytes 8 (is_whave s))) (zw (sp + 128)) (Z_to_le_bytes 8 (is_wnext s))) (zw (sp + 40)) (Z_to_le_bytes 8 WB)) (zw (sp + 88)) (Z_to_le_bytes 8 ((S + 104) / 2 ^ 3 + 2147450880))) (zw (sp + 96)) (Z_to_le_bytes 8 ((S + 96) / 2 ^ 3 + 2147450880))) (zw (sp + 104)) (Z_to_le_bytes 8 (S + 104))) (zw (sp + 112)) (Z_to_le_bytes 8 (S + 96))) (zw (sp + 120)) (Z_to_le_bytes 8 ((ZP + 24) / 2 ^ 3 + 2147450880))) (zw (sp + 16)) (Z_to_le_bytes 8 (is_wsize s))) (zw (sp + 8)) (Z_to_le_bytes 8 (is_wnext s + is_wsize s))) (zw (sp + 64)) (Z_to_le_bytes 8 (S + 7160))) (zw (sp + 72)) (Z_to_le_bytes 8 (P0 + ic_next_out c - (ir_out r - ic_avail_out c) mod 2 ^ 32))) (zw (sp + 80)) (Z_to_le_bytes 8 (Z.lxor (zaluw ALU_SLL (-1) (is_distbits s)) (-1)))) (SAVEDa S P0 WB ZP regs X).
  Proof.
    intros regs H10 H11 H2 Hir Hm Hgot Hvar HZb HSb R Hfr.
    unfold SAVEDa. cbv beta. cbn [x_wsize x_wnext x_whave x_dmask x_beg ffx_of].
    (*      (           ): one sentence per frame slot (26) *)
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cell
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_nil.
  Qed.

Lemma prologue_stepA : forall regs,
  getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) -> getr regs 2 = zw (sp + 240) -> 0 <= ir_out r < 2 ^ 32 ->
  exists R m', msteps s6a_segs (mkst regs ((waddr! AddrA.f_inflate_fast) : word) mem s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x258)) : word) m' s6a_rom)
    /\ KRa R /\ VREGSa I0 P0 (ff0_of s c) R /\ MEMIa (SAVEDa S P0 WB ZP regs X) m' (ic_outbuf c)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4.
Proof.
  intros regs H10 H11 H2 Hir.
  pose proof Hmap_sp as Hm. unfold mapped in Hm.
  pose proof (shbase_cells s6a_segs mem HSB) as (Hgot & Hvar).
  assert (HZb : ZP + 112 <= 2 ^ 59) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_Z; lia).
  assert (HSb : S + 7176 <= 2 ^ 59) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_S; lia).
  unfold cell in Hgot, Hvar.
  change (rdn s6a_segs mem (zw A_SHGOT) 8 = Some (Z_to_le_bytes 8 A_SHVAR))
    with (rdn s6a_segs mem (zw (0 + AddrA.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)) in Hgot.
  change (rdn s6a_segs mem (zw A_SHVAR) 8 = Some (Z_to_le_bytes 8 SHB))
    with (rdn s6a_segs mem (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) in Hvar.
  pose proof (isl_wsize _ _ _ _ _ _ _ Hsc) as Fwsize. pose proof (isl_whave _ _ _ _ _ _ _ Hsc) as Fwhave.
  pose proof (isl_wnext _ _ _ _ _ _ _ Hsc) as Fwnext.
  pose proof (isl_window _ _ _ _ _ _ _ Hsc) as Fwindow. cbn [q_window] in Fwindow.
  pose proof (isl_hold _ _ _ _ _ _ _ Hsc) as Fhold. pose proof (isl_bits _ _ _ _ _ _ _ Hsc) as Fbits.
  pose proof (isl_lencode _ _ _ _ _ _ _ Hsc) as Flencode. pose proof (isl_distcode _ _ _ _ _ _ _ Hsc) as Fdistcode.
  pose proof (isl_lenbits _ _ _ _ _ _ _ Hsc) as Flenbits. pose proof (isl_distbits _ _ _ _ _ _ _ Hsc) as Fdistbits.
  pose proof Hzin as Hzin0. rewrite Z.add_0_r in Hzin0.
  clear Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hrod Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW Hmap_P Hmap_Z Hmap_S.
  symex_open s6a_segs fastCa0 200%nat
    [true; true; false; true; false; false; false; false; true; true; false; true; true; false; false]
    [RVal (ELit A_SHVAR); RVal (ELit SHB);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EAdd (EVar 48%nat) (EVar 49%nat)); RVal (EVar 35%nat);
     RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat); RVal (EAdd (EVar 50%nat) (EVar 51%nat));
     RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
     RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat);
     RVal (ELit 0); RVal (EVar 46%nat); RVal (EVar 47%nat)]
    [(10, EVar 32%nat); (11, EVar 33%nat); (2, EAdd (EVar 34%nat) (ELit 240))]
    [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^32); (37%nat, 2^32); (38%nat, 2^31); (39%nat, 2^31);
     (40%nat, 2^31); (41%nat, 2^63); (42%nat, 2^64); (43%nat, 64); (44%nat, 2^63); (45%nat, 2^63); (46%nat, 16); (47%nat, 16);
     (48%nat, 2^63); (49%nat, 2^63); (50%nat, 2^63); (51%nat, 2^32)] NoRegions
    [ZP; ir_out r; sp; S; ic_avail_in c; ic_avail_out c; is_wsize s; is_whave s; is_wnext s; WB; is_hold s; is_bits s; LC; DC;
     is_lenbits s; is_distbits s; I0; ic_next_in c; P0; ic_next_out c] NoVals F0 F0'
    (mkst regs ((waddr! AddrA.f_inflate_fast) : word) mem s6a_rom) R HR Hfr Hms.
  (*      (           ): symex's five assertions, each in its own sentence, last goal first *)
  5: ob_sok_a.
  45-49: ob_sok_b.
  40-44: ob_sok_b.
  35-39: ob_sok_b.
  30-34: ob_sok_b.
  25-29: ob_sok_b.
  20-24: ob_sok_b.
  15-19: ob_sok_b.
  10-14: ob_sok_b.
  5-9: ob_sok_b.
  4: ob_fb. 3: ob_vb. 2: ob_pins.
  1: ob_sc_a.
  59-65: ob_sc_b.
  52-58: ob_sc_b.
  45-51: ob_sc_b.
  38-44: ob_sc_b.
  31-37: ob_sc_b.
  24-30: ob_sc_b.
  17-23: ob_sc_b.
  10-16: ob_sc_b.
  3-9: ob_sc_b.
  1-2: ob_sc_b.
  (*      (           ): the side goals left by the assertions, one per sentence, last first *)
  47: if1_close.
  46: if1_close.
  45: if1_close.
  44: if1_close.
  43: if1_close.
  42: if1_close.
  41: if1_close.
  40: if1_close.
  39: if1_close.
  38: if1_close.
  37: if1_close.
  36: if1_close.
  35: if1_close.
  34: if1_close.
  33: if1_close.
  32: if1_close.
  31: if1_close.
  30: if1_close.
  29: if1_close.
  28: if1_close.
  27: if1_close.
  26: if1_close.
  25: if1_close.
  24: if1_close.
  23: if1_close.
  22: if1_close.
  21: if1_close.
  20: if1_close.
  19: if1_close.
  18: if1_close.
  17: if1_close.
  16: if1_close.
  15: if1_close.
  14: if1_close.
  13: if1_close.
  12: if1_close.
  11: if1_close.
  10: if1_close.
  9: if1_close.
  8: if1_close.
  7: if1_close.
  6: if1_close.
  5: if1_close.
  4: if1_close.
  3: if1_close.
  2: if1_close.
  1: if1_close.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "PA1-LEFT" G end.
  exists R. eexists. split; [exact Hms|].
  split.
  { unfold KREGSa. cbn [x_last x_end x_beg x_wsize x_whave x_wnext ffx_of]. rewrite !wrap32_eqmod.
    repeat match goal with |- _ /\ _ => split end.
    (*      (           ): one sentence per register (17), last goal first *)
    17: kreg HR.
    16: kreg HR.
    15: kreg HR.
    14: kreg HR.
    13: kreg HR.
    12: kreg HR.
    11: kreg HR.
    10: kreg HR.
    9: kreg HR.
    8: kreg HR.
    7: kreg HR.
    6: kreg HR.
    5: kreg HR.
    4: kreg HR.
    3: kreg HR.
    2: kreg HR.
    1: kreg HR.
  }
  split.
  { unfold VREGSa. cbn [f_in f_out f_hold f_bits ff0_of].
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      let G := fresh "A" in symex_reg HR n as G; first [exact G | rewrite G; f_equal; mlia | match goal with |- ?GG => idtac "PA1-VREG" GG end] end. }
  split.
  2:{ split; apply Hfr; reflexivity. }
  split.
  { apply (FINV_weaken (FF0 sp) (FF1 sp P0 (arr_len (ic_outbuf c)))); [| apply FF0_FF1]. unfold FF0.
    lazymatch goal with |- FINV _ _ _ _ _ _ _ (wbytes ?M (zw sp) (Z_to_le_bytes 8 ?v)) =>
      pose proof (FINV_store_sp C nil M 0 8 v) as HF0; rewrite Z.add_0_r in HF0; apply HF0; [| lia | cbn; lia]; clear HF0
    | |- _ => idtac end.
    repeat (apply (FINV_store_sp C); [|slia|cbn; slia]). exact (FINV_init C). }
  split.
  { (* the SAVEDa frame slots *)
    exact (if1_savedA regs H10 H11 H2 Hir Hm Hgot Hvar HZb HSb R Hfr). }
  split; [apply SAVEDa_ok|].
  split.
  { lazymatch goal with |- cells _ (wbytes ?M (zw sp) (Z_to_le_bytes 8 ?v)) _ _ _ _ _ =>
      pose proof (out_store_sp C M (arr_get (ic_outbuf c)) 0 8 v) as HO0; rewrite Z.add_0_r in HO0; apply HO0; [| lia | cbn; lia]; clear HO0
    | |- _ => idtac end.
    repeat (apply (out_store_sp C); [|slia|cbn; slia]). exact Hout. }
  split; [reflexivity | exact Hout_b].
Qed.
End Walk.
End FXG.
