(*                         (claim             ,         's helper line                    ): from         's staged copy md5           PROOF-ONLY
   speed edits, statements unchanged: text-local     step 1 (`Local Ltac Z.euclidean_division_equations_cleanup ::=
   idtac.`); slot_cell tries cell_write_other first (a store that misses the cell no longer pays a failing lia); SAVEDa's
   frame cells one sentence each; KREG's conjunct split its own sentence. *)
(*         (ASan back-mode inflate_fast,           ;                  from J6A/If6a_1.v md5         ): the Walk section over
   J6BA/IfwCtxA.iff_pre_wA (infback.c's fixed tables, the window free, the footprint in the record), in the
   footprint form (symexF / mstepsF). Top-level definitions stay J6A's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfwCtxA IfwShA IfFpTac.
Local Ltac symexF_acc ::= acc_fast.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* U's If6_1 helpers, image-free *)
Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : footprint}.
Variable C : iff_pre_wA RNG s6a_segs IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX IbCtx6a.RODA_LO IbCtx6a.RODA_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S (is_lencode s)).
Local Notation DC := (codeptr_addr IbCtx6a.IB_LENFIX IbCtx6a.IB_DISTFIX S (is_distcode s)).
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
(* the footprint (J6BA/IfwCtxA's record, J6BA/IfwShA's code tables) *)
Let Rgf := ifp_rgf C. Let RgZ := ifp_rgZ C. Let RgS := ifp_rgS C. Let RgI := ifp_rgI C. Let RgP := ifp_rgP C.
Let RgW := ifp_rgW C. Let RgL := ifp_rgL C. Let RgD := ifp_rgD C. Let Rgimg := ifp_rgimg C.
Let RsZ := ifp_rsZ C. Let RsS := ifp_rsS C. Let RsI := ifp_rsI C. Let RsP := ifp_rsP C. Let RsW := ifp_rsW C.
Let RsL := ifp_rsL C. Let RsD := ifp_rsD C.
Let Rlc := lc_rng C. Let Rdc := dc_rng C. Let Rslc := lc_rsh C. Let Rsdc := dc_rsh C.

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
Local Ltac slot_cell :=   (*              speed: the common case (a store that misses the cell) first *)
  repeat (first [ apply cell_write_other; rewrite ?length_Z_to_le_bytes; [|cbn; lia|cbn; lia|lia|cbn; lia|cbn; lia]
                | apply cell_write_same; rewrite ?length_Z_to_le_bytes; cbn; lia ]).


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
  pose proof (islw_wsize _ _ _ _ _ _ _ Hsc) as Fwsize. pose proof (islw_whave _ _ _ _ _ _ _ Hsc) as Fwhave.
  pose proof (islw_wnext _ _ _ _ _ _ _ Hsc) as Fwnext.
  pose proof (islw_window _ _ _ _ _ _ _ Hsc) as Fwindow. cbn [q_window] in Fwindow.
  pose proof (islw_hold _ _ _ _ _ _ _ Hsc) as Fhold. pose proof (islw_bits _ _ _ _ _ _ _ Hsc) as Fbits.
  pose proof (islw_lencode _ _ _ _ _ _ _ Hsc) as Flencode. pose proof (islw_distcode _ _ _ _ _ _ _ Hsc) as Fdistcode.
  pose proof (islw_lenbits _ _ _ _ _ _ _ Hsc) as Flenbits. pose proof (islw_distbits _ _ _ _ _ _ _ Hsc) as Fdistbits.
  pose proof Hzin as Hzin0. rewrite Z.add_0_r in Hzin0.
  clear Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hrod Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW Hmap_P Hmap_Z Hmap_S.
  time symexF s6a_segs fastCa0 200%nat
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
  all: try apart.
  all: try sh_rd.
  all: try symex_read_auto.
  all: try side.
  all: try mlia.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "PA1-LEFT" G end.
  exists R. eexists. split; [exact Hms|].
  split.
  { unfold KREGSa. cbn [x_last x_end x_beg x_wsize x_whave x_wnext ffx_of]. rewrite !wrap32_eqmod.
    repeat match goal with |- _ /\ _ => split end.
    all: lazymatch goal with |- getr _ ?n = _ =>
      let G := fresh "A" in symex_reg HR n as G; rewrite G;
      first [ reflexivity
            | rewrite shadow_of_div; reflexivity
            | f_equal; mlia
            | rewrite shadow_of_div; f_equal; mlia
            | match goal with |- ?GG => idtac "PA1-KREG" GG end ] end. }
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
    repeat (apply (FINV_store_sp C); [|lia|cbn; lia]). exact (FINV_init C). }
  split.
  { unfold SAVEDa. cbv beta. cbn [x_wsize x_wnext x_whave x_dmask x_beg ffx_of].
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    try (apply fcells_cons; [rewrite ?Z.add_0_r; eapply cell_mod; [ slot_cell | first [ reflexivity | rewrite shadow_of_div; reflexivity | change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite negmask_mod64 by lia; rewrite zmask_pow2 by lia; apply Z.mod_small; pose proof (Z.pow_le_mono_r 2 (is_distbits s) 15 ltac:(lia) ltac:(lia)); change (2 ^ 15) with 32768 in *; lia | rewrite wrap32_eqmod; f_equal; mlia | f_equal; mlia | match goal with |- ?GG => idtac "PA1-SLOT" GG end ] ] |]).
    apply fcells_nil. }
  split; [apply SAVEDa_ok|].
  split.
  { lazymatch goal with |- cells _ (wbytes ?M (zw sp) (Z_to_le_bytes 8 ?v)) _ _ _ _ _ =>
      pose proof (out_store_sp C M (arr_get (ic_outbuf c)) 0 8 v) as HO0; rewrite Z.add_0_r in HO0; apply HO0; [| lia | cbn; lia]; clear HO0
    | |- _ => idtac end.
    repeat (apply (out_store_sp C); [|lia|cbn; lia]). exact Hout. }
  split; [reflexivity | exact Hout_b].
Qed.
End Walk.
End FXG.
