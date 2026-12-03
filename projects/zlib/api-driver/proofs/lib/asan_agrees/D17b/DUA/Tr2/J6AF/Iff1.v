(*      SPEED EDITION 2 (           ,           ; proof only, statements and About SAME as edition 1         ): the side goals of the frame-store carries over FINV and out (FINV_store_sp / out_store_sp) tried first by slia_sp, lia over the frame bounds Hsp0 / Hsp1 alone, the whole-context lia as the fallback. *)
(*      SPEED EDITION 1 (           , round c41; proof only, statements SAME): a text-local open split symexF_open (E1/SymEx2F.symexF word for word, its assertions left open) with the closers run one goal per sentence; SAVEDa one cell per sentence by slot_cellF (each side goal first by lia over the frame bounds Hsp0 / Hsp1 alone, the whole-context lia as the fallback); KREGSa / VREGSa without the walk's memory and frame facts; the five post all: one goal per sentence; the zify flag line #[local] (the     's              ; every J6AF importer sets its own flag before its first proof). Published PROVISIONAL under the     's        TfA       ; a further speed edition follows as SUPERSEDES. *)
(*         (          ;                  from J6A/If6a_1.v md5         ): the Walk section over
   J6AF/IfCtxF.iff_preA (the footprint in the record), in the footprint form (symexF / mstepsF). Normal mode;
   top-level definitions stay J6A's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpeca IfSpec6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfFpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Import IfCtxF IfFpTacF IfShF.
Local Ltac symexF_acc ::= acc_fastF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* U's If6_1 helpers, image-free *)
Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : footprint}.
Variable C : iff_preA RNG s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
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
(* the footprint (J6AF/IfCtxF's record, J6AF/IfShF's code tables) *)
Let Rgf := ifp_rgf C. Let RgZ := ifp_rgZ C. Let RgS := ifp_rgS C. Let RgI := ifp_rgI C. Let RgP := ifp_rgP C.
Let RgW := ifp_rgW C. Let RgL := ifp_rgL C. Let RgD := ifp_rgD C. Let Rgimg := ifp_rgimg C.
Let RsZ := ifp_rsZ C. Let RsS := ifp_rsS C. Let RsI := ifp_rsI C. Let RsP := ifp_rsP C. Let RsW := ifp_rsW C.
Let RsL := ifp_rsL C. Let RsD := ifp_rsD C.
Let Rlc := lc_rng C. Let Rdc := dc_rng C. Let Rslc := lc_rsh C. Let Rsdc := dc_rsh C.
Local Ltac acc_fastF_hook ::= first [ faddr_acc C | win_acc C ].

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
Local Ltac slot_cell :=
  repeat (first [ apply cell_write_same; rewrite ?length_Z_to_le_bytes; cbn; lia
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [|cbn; lia|cbn; lia|lia|cbn; lia|cbn; lia] ]).
(*      (           ): slot_cell with each side goal tried first by lia over the frame bounds SB0 / SB1 alone (the
   cell and store addresses are sp plus constants), the whole-context lia as the fallback *)
Local Ltac slia_sp :=
  first [ solve [ match goal with A : AddrA.img_hi <= sp, B : sp + 240 < 2 ^ 63 |- _ => clear - A B; lia end ]
        | lia ].
Local Ltac slot_cellF :=
  repeat (first [ apply cell_write_same; rewrite ?length_Z_to_le_bytes; cbn; slia_sp
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes;
                  [|cbn; slia_sp|cbn; slia_sp|slia_sp|cbn; slia_sp|cbn; slia_sp] ]).
(*      (           ): the per-goal parts of obF_acc / obF_sok, for one goal per sentence (                   ) *)
Local Ltac obA1 := cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obS1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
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
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.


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

Lemma prologue_stepA : forall regs,
  getr regs 10 = zw ZP -> getr regs 11 = zw (ir_out r) -> getr regs 2 = zw (sp + 240) -> 0 <= ir_out r < 2 ^ 32 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_inflate_fast) : word) mem s6a_rom)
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
  symexF_open s6a_segs fastCa0 200%nat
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
     is_lenbits s; is_distbits s; I0; ic_next_in c; P0; ic_next_out c] NoVals F0 F0' RNG
    (mkst regs ((waddr! AddrA.f_inflate_fast) : word) mem s6a_rom) R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]).
  64: obA1.
  63: obA1.
  62: obA1.
  61: obA1.
  60: obA1.
  59: obA1.
  58: obA1.
  57: obA1.
  56: obA1.
  55: obA1.
  54: obA1.
  53: obA1.
  52: obA1.
  51: obA1.
  50: obA1.
  49: obA1.
  48: obA1.
  47: obA1.
  46: obA1.
  45: obA1.
  44: obA1.
  43: obA1.
  42: obA1.
  41: obA1.
  40: obA1.
  39: obA1.
  38: obA1.
  37: obA1.
  36: obA1.
  35: obA1.
  34: obA1.
  33: obA1.
  32: obA1.
  31: obA1.
  30: obA1.
  29: obA1.
  28: obA1.
  27: obA1.
  26: obA1.
  25: obA1.
  24: obA1.
  23: obA1.
  22: obA1.
  21: obA1.
  20: obA1.
  19: obA1.
  18: obA1.
  17: obA1.
  16: obA1.
  15: obA1.
  14: obA1.
  13: obA1.
  12: obA1.
  11: obA1.
  10: obA1.
  9: obA1.
  8: obA1.
  7: obA1.
  6: obA1.
  5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
  49: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  48: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  47: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  46: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  45: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  44: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  43: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  42: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  41: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  40: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  39: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  38: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  37: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  36: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  35: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  34: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  33: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  32: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  31: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  30: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  29: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  28: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  27: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  26: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  25: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  24: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  23: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  22: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  21: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  20: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  19: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  18: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  17: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  16: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  15: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  14: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  13: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  12: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  11: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  10: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  9: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  8: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  7: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  6: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  5: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
  65: (symex_cbn; symex_auto).
  64: (symex_cbn; symex_auto).
  63: (symex_cbn; symex_auto).
  62: (symex_cbn; symex_auto).
  61: (symex_cbn; symex_auto).
  60: (symex_cbn; symex_auto).
  59: (symex_cbn; symex_auto).
  58: (symex_cbn; symex_auto).
  57: (symex_cbn; symex_auto).
  56: (symex_cbn; symex_auto).
  55: (symex_cbn; symex_auto).
  54: (symex_cbn; symex_auto).
  53: (symex_cbn; symex_auto).
  52: (symex_cbn; symex_auto).
  51: (symex_cbn; symex_auto).
  50: (symex_cbn; symex_auto).
  49: (symex_cbn; symex_auto).
  48: (symex_cbn; symex_auto).
  47: (symex_cbn; symex_auto).
  46: (symex_cbn; symex_auto).
  45: (symex_cbn; symex_auto).
  44: (symex_cbn; symex_auto).
  43: (symex_cbn; symex_auto).
  42: (symex_cbn; symex_auto).
  41: (symex_cbn; symex_auto).
  40: (symex_cbn; symex_auto).
  39: (symex_cbn; symex_auto).
  38: (symex_cbn; symex_auto).
  37: (symex_cbn; symex_auto).
  36: (symex_cbn; symex_auto).
  35: (symex_cbn; symex_auto).
  34: (symex_cbn; symex_auto).
  33: (symex_cbn; symex_auto).
  32: (symex_cbn; symex_auto).
  31: (symex_cbn; symex_auto).
  30: (symex_cbn; symex_auto).
  29: (symex_cbn; symex_auto).
  28: (symex_cbn; symex_auto).
  27: (symex_cbn; symex_auto).
  26: (symex_cbn; symex_auto).
  25: (symex_cbn; symex_auto).
  24: (symex_cbn; symex_auto).
  23: (symex_cbn; symex_auto).
  22: (symex_cbn; symex_auto).
  21: (symex_cbn; symex_auto).
  20: (symex_cbn; symex_auto).
  19: (symex_cbn; symex_auto).
  18: (symex_cbn; symex_auto).
  17: (symex_cbn; symex_auto).
  16: (symex_cbn; symex_auto).
  15: (symex_cbn; symex_auto).
  14: (symex_cbn; symex_auto).
  13: (symex_cbn; symex_auto).
  12: (symex_cbn; symex_auto).
  11: (symex_cbn; symex_auto).
  10: (symex_cbn; symex_auto).
  9: (symex_cbn; symex_auto).
  8: (symex_cbn; symex_auto).
  7: (symex_cbn; symex_auto).
  6: (symex_cbn; symex_auto).
  5: (symex_cbn; symex_auto).
  4: (symex_cbn; symex_auto).
  3: (symex_cbn; symex_auto).
  2: (symex_cbn; symex_auto).
  1: (symex_cbn; symex_auto).
  48: try apart.
  47: try apart.
  46: try apart.
  45: try apart.
  44: try apart.
  43: try apart.
  42: try apart.
  41: try apart.
  40: try apart.
  39: try apart.
  38: try apart.
  37: try apart.
  36: try apart.
  35: try apart.
  34: try apart.
  33: try apart.
  32: try apart.
  31: try apart.
  30: try apart.
  29: try apart.
  28: try apart.
  27: try apart.
  26: try apart.
  25: try apart.
  24: try apart.
  23: try apart.
  22: try apart.
  21: try apart.
  20: try apart.
  19: try apart.
  18: try apart.
  17: try apart.
  16: try apart.
  15: try apart.
  14: try apart.
  13: try apart.
  12: try apart.
  11: try apart.
  10: try apart.
  9: try apart.
  8: try apart.
  7: try apart.
  6: try apart.
  5: try apart.
  4: try apart.
  3: try apart.
  2: try apart.
  1: try apart.
  33: try sh_rd.
  32: try sh_rd.
  31: try sh_rd.
  30: try sh_rd.
  29: try sh_rd.
  28: try sh_rd.
  27: try sh_rd.
  26: try sh_rd.
  25: try sh_rd.
  24: try sh_rd.
  23: try sh_rd.
  22: try sh_rd.
  21: try sh_rd.
  20: try sh_rd.
  19: try sh_rd.
  18: try sh_rd.
  17: try sh_rd.
  16: try sh_rd.
  15: try sh_rd.
  14: try sh_rd.
  13: try sh_rd.
  12: try sh_rd.
  11: try sh_rd.
  10: try sh_rd.
  9: try sh_rd.
  8: try sh_rd.
  7: try sh_rd.
  6: try sh_rd.
  5: try sh_rd.
  4: try sh_rd.
  3: try sh_rd.
  2: try sh_rd.
  1: try sh_rd.
  18: try symex_read_auto.
  17: try symex_read_auto.
  16: try symex_read_auto.
  15: try symex_read_auto.
  14: try symex_read_auto.
  13: try symex_read_auto.
  12: try symex_read_auto.
  11: try symex_read_auto.
  10: try symex_read_auto.
  9: try symex_read_auto.
  8: try symex_read_auto.
  7: try symex_read_auto.
  6: try symex_read_auto.
  5: try symex_read_auto.
  4: try symex_read_auto.
  3: try symex_read_auto.
  2: try symex_read_auto.
  1: try symex_read_auto.
  18: try side.
  17: try side.
  16: try side.
  15: try side.
  14: try side.
  13: try side.
  12: try side.
  11: try side.
  10: try side.
  9: try side.
  8: try side.
  7: try side.
  6: try side.
  5: try side.
  4: try side.
  3: try side.
  2: try side.
  1: try side.
  16: try mlia.
  15: try mlia.
  14: try mlia.
  13: try mlia.
  12: try mlia.
  11: try mlia.
  10: try mlia.
  9: try mlia.
  8: try mlia.
  7: try mlia.
  6: try mlia.
  5: try mlia.
  4: try mlia.
  3: try mlia.
  2: try mlia.
  1: try mlia.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "PA1-LEFT" G end.
  exists R. eexists. split; [exact Hms|].
  split.
  { clear Hms Hfr.   (*      (           ): the walk's memory and frame facts are not used here *)
    unfold KREGSa. cbn [x_last x_end x_beg x_wsize x_whave x_wnext ffx_of]. rewrite !wrap32_eqmod.
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      let G := fresh "A" in symex_reg HR n as G; rewrite G;
      first [ reflexivity
            | rewrite shadow_of_div; reflexivity
            | f_equal; mlia
            | rewrite shadow_of_div; f_equal; mlia
            | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end. }
  split.
  { clear Hms Hfr.   (*      (           ): the walk's memory and frame facts are not used here *)
    unfold VREGSa. cbn [f_in f_out f_hold f_bits ff0_of].
    repeat match goal with |- _ /\ _ => split end;
    lazymatch goal with |- getr _ ?n = _ =>
      let G := fresh "A" in symex_reg HR n as G; first [exact G | rewrite G; f_equal; mlia | match goal with |- ?GG => idtac "PA1-VREG" GG end] end. }
  split.
  2:{ split; apply Hfr; reflexivity. }
  split.
  { clear HR Hfr Hms.
    apply (FINV_weaken (FF0 sp) (FF1 sp P0 (arr_len (ic_outbuf c)))); [| apply FF0_FF1]. unfold FF0.
    lazymatch goal with |- FINV _ _ _ _ _ _ _ (wbytes ?M (zw sp) (Z_to_le_bytes 8 ?v)) =>
      pose proof (FINV_store_sp C nil M 0 8 v) as HF0; rewrite Z.add_0_r in HF0; apply HF0; [| slia_sp | cbn; slia_sp]; clear HF0
    | |- _ => idtac end.
    repeat (apply (FINV_store_sp C); [|slia_sp|cbn; slia_sp]). exact (FINV_init C). }
  split.
  { clear HR Hfr Hms. pose proof Hsp0 as SB0. pose proof Hsp1 as SB1.
    unfold SAVEDa. cbv beta. cbn [x_wsize x_wnext x_whave x_dmask x_beg ffx_of].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod;
      [ slot_cellF
      | first [ reflexivity
              | rewrite shadow_of_div; reflexivity
              | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small;
                pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia
              | rewrite wrap32_eqmod; f_equal; mlia
              | f_equal; mlia
              | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |].
    apply fcells_nil. }
  split; [apply SAVEDa_ok|].
  split.
  { clear HR Hfr Hms.
    lazymatch goal with |- cells _ (wbytes ?M (zw sp) (Z_to_le_bytes 8 ?v)) _ _ _ _ _ =>
      pose proof (out_store_sp C M (arr_get (ic_outbuf c)) 0 8 v) as HO0; rewrite Z.add_0_r in HO0; apply HO0; [| slia_sp | cbn; slia_sp]; clear HO0
    | |- _ => idtac end.
    repeat (apply (out_store_sp C); [|slia_sp|cbn; slia_sp]). exact Hout. }
  split; [reflexivity | exact Hout_b].
Qed.
End Walk.
End FXG.
