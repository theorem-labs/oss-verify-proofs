(* reloc14 37ab991a136316e5db3e8903ee081a6d *)
(*              (ASan deflateParams, the raw walks, part 2,           ): from + 0x144 to the flush decision, ZdPrimeA1's
   recipe over ZdParamsA1's frame: [apa_lfA] + 0x1c8, last_flush == -2 (no flush, on to + 0x1e8) or not (the flush,
   + 0x254); [apa_cmpA] + 0x144, strategy == s->strategy and configuration_table[s->level].func ==
   configuration_table[level].func (on to + 0x1e8), else + 0x1c8. The function pointers are read through the unwritten
   RELRO page ([cfg_funcA_ro], ZdReset2A1.cfg_rowA's recipe). U: DU/Zd/ZdParamsRawU.dp_args. *)
(*                        (                          , for           's cfg chain): the r2 port of        
   D17b/DUA/Zd/ZdParamsA2.v (md5         , replay 0) to D17b/DUA/Tr2/Zd/ZdParamsA2.v:           's relabel_a1 (2 LAYOUT,
   2 IMGLEN) and repath_a1 (16 From), then by hand (     the 11-15 DECIMAL image and shadow addresses by name):
   - apa_cmpA's premise on the image's shadow (11-15: two decimals) is
     rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo), the form of the placed
     Zd/ZdParamsStmtA; the walk computes it to numbers at its start;
   - cfg_shc8 (local) names the configuration table and its shadow (A_dkitF's cfg_shc_* RETARGET r1 form:
     shadow_of AddrA.d_configuration_table + 1 + 2 * l); apa_cmpA's two remember lines name the table; cfg_shv after
     each cfg_shc8 rewrite brings that side to SZC's computed form;
   - the cited         D17b/DUA/Sp/A_tr_IA (not ported:                  ) is replaced by LOCAL copies (   ) of its
     bytes_at_pristineA (verbatim) and ro_CB_relroA, stated over ABase.ARELRO_LO / ARELRO_HI BY NAME (its
     ro_CB_relro_namedA's form and proof; the 11-15 shape had the page as two literals);
   - cfg_funcA_ro (statement unchanged; proof only) reads each row's func cell from the r2 image: the placed
     Zd/A_drStmt's literal cfg_tab_bytesA, through which the 11-15 proof read the table, still lists the 11-15 image's
     compress_func pointers. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_flag.   (*              A_tr_IA dropped, local     copies below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_drStmt ZdParamsA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(* ----            ,      LOCAL copies from         D17b/DUA/Sp/A_tr_IA.v (not ported;                    the one
   name this text cites from it), same names. bytes_at_pristineA: its l.92-105 VERBATIM. ro_CB_relroA: the statement of
   its ro_CB_relro_namedA (l.110-115: the RELRO page by ABase's names, never the 11-15 literals), whose proof (l.116-125)
   is the proof here. If A_tr_IA is ever ported, one cut re-points this text to it (or it to this) ---- *)
(** an image range with no overlay reads as the image (U_zmisc's bytes_at_pristine) *)
Lemma bytes_at_pristineA : forall (M : word -> option byte) a n bs,
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> M x = None) ->
  image_bytes psegs a n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegs M a bs.
Proof.
  intros M a n. revert a. induction n as [|n IH]; intros a bs HP HI Ha Hn; cbn [image_bytes] in HI.
  - injection HI as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - destruct (seg_rom psegs (wa a)) as [b|] eqn:E; [|discriminate].
    destruct (image_bytes psegs (a + 1) n) as [r|] eqn:E2; [|discriminate]. injection HI as <-.
    pose proof (IH (a + 1) r ltac:(intros x Hx; apply HP; lia) E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. unfold mrd. rewrite (HP (wa a)) by (rewrite wa_unsigned by lia; lia). exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
Qed.

(** the RELRO page unwritten (relro_noneA's form): its bytes as one readable cell run; the page by ABase's names *)
Lemma ro_CB_relroA : forall (M : word -> option byte) a n bs,
  (forall i, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= i
             < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI -> M (wa i) = None) ->
  image_bytes psegs a n = Some bs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO <= a ->
  a + Z.of_nat n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI -> ro_cells psegs M a [CB n bs].
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_LO,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ARELRO_HI.
  intros M a n bs HP HI Hlo Hhi.
  pose proof (image_bytes_length psegs n a bs HI) as L.
  split; [cbn; split; [exact L| exact I]|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  apply (bytes_at_pristineA M a n bs); [| exact HI| lia| lia].
  intros x Hx. rewrite <- (bv_of_unsigned x) || idtac.
  pose proof (HP (bv_unsigned x) ltac:(lia)) as E. unfold wa in E.
  rewrite Z_to_bv_bv_unsigned in E || rewrite bv_of_unsigned in E || idtac. exact E.
Qed.

(** configuration_table[l].func through the unwritten RELRO page *)
Definition cfg_fcellA (l : Z) : list cell := [C8 (Z_to_bv 64 (DeflPremA.cfg_funcA l))].


Lemma cfg_funcA_ro : forall (m : mem) l, DeflPremA.relro_noneA m -> 0 <= l <= 9 ->
  ro_cells psegs m (AddrA.d_configuration_table + (16 * l + 8)) (cfg_fcellA l).
Proof.
  (*             r2 port: the 11-15 proof read the whole table through the placed            's literal
     cfg_tab_bytesA, which still lists the 11-15 image's three compress_func pointers (false in r2; reported to
               ). Here each row's 8-byte func cell is read from the r2 image itself: its bytes are those of
     DeflPremA.cfg_funcA l (the r2 AddrA names), which is what the lemma states. *)
  intros m l HR Hl.
  assert (IB : image_bytes psegs (AddrA.d_configuration_table + (16 * l + 8)) 8 = Some (cells_bytes (cfg_fcellA l))).
  { assert (HIN : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
    destruct HIN as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]; vm_compute;
      repeat first [reflexivity | (apply bv_eq; vm_compute; reflexivity) | f_equal]. }
  pose proof (ro_CB_relroA m _ 8 _ ltac:(intros i Hi; apply HR; exact Hi) IB
                ltac:(unfold ABase.ARELRO_LO; lia) ltac:(unfold ABase.ARELRO_HI; lia)) as RT.
  destruct RT as (_ & B). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  split; [cbn; tauto | exact B].
Qed.

Lemma cfg_funcA_range : forall l, 0 < DeflPremA.cfg_funcA l < 2 ^ 31.
Proof. intros l. unfold DeflPremA.cfg_funcA. destruct (l =? 0); [| destruct (l <=? 3)]; vm_compute; split; reflexivity. Qed.

Lemma eqb_lit_eqA : forall x, bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 x) = true.
Proof. intros x. unfold bv_eqb. apply Z.eqb_refl. Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section Walk.
Context {rc : runConstT}.

(** + 0x1c8: last_flush; -2 goes on to + 0x1e8 (no flush), anything else to + 0x25c (the flush).
                     , zlib 1.4 image (deflateParams at [a1115]): the flush block starts at [a1115] = + 0x25c (1.3.1:
    + 0x254); `               ` at [a1115] *)
Lemma apa_lfA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp S lf : Z) (Q : machine_state -> Prop)
    (m : mem) (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 lf)] -> shz0 psegs m S 5968 -> -2 ^ 31 <= lf < 2 ^ 31 ->
  (forall y14 : word, lf = -2 ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 (-2)) x11 x12 x13 y14 x15 x16 x17 x18 x19
                (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x1e8)) fc None m (seg_rom psegs))) ->
  (lf <> -2 ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) (Z_to_bv 64 lf) x11 x12 x13 (Z_to_bv 64 (-2)) x15 x16 x17 x18 x19
                (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x25c)) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 S) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 2147450880)
             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x1c8)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp S lf Q m x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 RIMG RS RSS S0 S8 S47 CLF SZS LFR KS KF.
  unfold shz0 in SZS. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  (* add a0,s1,76 ; srl ; add ; lb shadow(S + 76) ; bnez ; lw last_flush ; li a4,-2 ; bne a0,a4 *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small lf) by lia. zstep. zstep.
  destruct (Z.eq_dec lf (-2)) as [EL|EL].
  - subst lf. rewrite eqb_lit_eqA. cbn [negb]. apply KS. reflexivity.
  - rewrite (ZdParamsA1.eqb_lit_neqA lf (-2)) by lia. cbn [negb]. apply KF. exact EL.
Qed.

(** the function pointer's shadow byte: row l, offset 8 (the second granule of the row) *)
Lemma cfg_shc8 : forall cb l, cb = AddrA.d_configuration_table + 16 * l -> 0 <= l <= 9 ->
  (cb + 8) ≫ 3 + 2147450880 = shadow_of AddrA.d_configuration_table + 1 + 2 * l.
Proof.
  intros cb l -> Hl. unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.
(*             r2 port: bring cfg_shc8's right side to the computed form apa_cmpA gives the table's shadow fact SZC *)
Local Ltac cfg_shv :=
  unfold shadow_of, SHB;
  let v := eval vm_compute in (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) in
  change (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) with v.

(** + 0x144: strategy == s->strategy and the two levels' functions equal go on to + 0x1e8, else + 0x1c8 *)
Lemma apa_cmpA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (pv S lvl strategy st0 lv0 za zf : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz gm nm : word)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG S 5968 -> rng RNG (shadow_of S) 746 ->
  rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
  rng RNG pv 112 -> 0 < pv -> pv mod 8 = 0 -> pv + 112 <= 2 ^ 47 ->
  0 < S -> S mod 8 = 0 -> S + 5968 <= 2 ^ 47 ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m (S + 152) (A_drStmt.drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv0) (Z_to_bv 64 st0) gm nm) ->
  shz0 psegs m S 5968 -> shz0 psegs m AddrA.d_configuration_table 160 -> DeflPremA.relro_noneA m ->
  0 <= lv0 <= 9 -> 0 <= lvl <= 9 -> 0 <= strategy <= 4 -> -2 ^ 31 <= st0 < 2 ^ 31 ->
  (forall y10 y14 y15 : word, strategy = st0 -> DeflPremA.cfg_funcA lv0 = DeflPremA.cfg_funcA lvl ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) (Z_to_bv 64 S) y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                x13 y14 y15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (Z.shiftr (S + 196) 3))
                x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x1e8)) fc None m (seg_rom psegs))) ->
  (forall y10 y14 y15 : word, strategy <> st0 \/ DeflPremA.cfg_funcA lv0 <> DeflPremA.cfg_funcA lvl ->
     evtF psegs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 200)) (Z_to_bv 64 S) y10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy)
                x13 y14 y15 x16 x17 (Z_to_bv 64 (S + 196)) x19 (Z_to_bv 64 2147450880)
                (Z_to_bv 64 (shadow_of (S + 200))) (Z_to_bv 64 (Z.shiftr (S + 196) 3))
                x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 (AddrA.f_deflateParams + 0x1c8)) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 lvl) (Z_to_bv 64 strategy) x13 (Z_to_bv 64 (pv + 56)) x15 x16 x17
             x18 x19 (Z_to_bv 64 2147450880) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (AddrA.f_deflateParams + 0x144)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc pv S lvl strategy st0 lv0 za zf Q m bs ml pm ma ss msx la pl mc mlz gm nm x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x15 x16 x17 x18 x19 x21 x22 x23
    x24 x25 x26 x27 x28 x29 x30 x31 RIMG RS RSS RCS RPV PV0 PV8 PV47 S0 S8 S47 ZS CLS SZS SZC HR LV0 LVL STR ST0 KE KC.
  unfold A_drStmt.drA_ms in CLS.
  unfold shz0 in SZS, SZC. rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrA.d_configuration_table 160) in SZC by (vm_compute; try reflexivity; discriminate).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS. change (Z.to_nat (160 / 8)) with 20%nat in SZC.
  unfold shadow_of in SZS, SZC, RSS, RCS |- *. unfold SHB in SZS, SZC, RSS, RCS |- *.
  let v := eval vm_compute in (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) in
    change (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) with v in SZC.
  (*             r2 port: the image's shadow range in numbers, as the 11-15 premise had it *)
  let lo := eval vm_compute in (Z.shiftr AddrA.img_lo 3 + 2147450880) in
    change (Z.shiftr AddrA.img_lo 3 + 2147450880) with lo in RCS.
  let hi := eval vm_compute in (Z.shiftr AddrA.img_hi 3 + 2147450880) in
    change (Z.shiftr AddrA.img_hi 3 + 2147450880) with hi in RCS.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN20 : Z.of_nat (length (repeat (Z_to_bv 8 0) 20)) = 20) by (rewrite repeat_length; reflexivity).
  pose proof (cfg_funcA_ro m lv0 HR LV0) as R0. pose proof (cfg_funcA_ro m lvl HR LVL) as R1.
  unfold cfg_fcellA in R0, R1.
  pose proof (cfg_funcA_range lv0) as F0. pose proof (cfg_funcA_range lvl) as F1.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  (* ld s1 = state ; add s0,s1,200 ; srl s5 ; add s5 ; lb shadow(S + 200) ; bnez ; lw s->strategy ; add s2,s1,196 ;
     srl s6 ; bne a2,a0 *)
  zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 200) 25. sh_rd SZS 25. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st0) by lia. zstep. zstep. zstep.
  replace (SVS + 25) with (Z.shiftr (S + 200) 3 + 2147450880)
    by (unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  destruct (Z.eq_dec strategy st0) as [ES|ES].
  2:{ rewrite (ZdParamsA1.eqb_lit_neqA strategy st0) by lia. cbn [negb]. apply KC. left. exact ES. }
  subst st0. rewrite eqb_lit_eqA. cbn [negb].
  (* add a0,s6,s4 ; lb shadow(S + 196) ; bnez ; lw s->level *)
  zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small lv0) by lia.
  (* auipc ; sll a0,a0,4 ; add a4 = configuration_table ; add a0,a4,a0 ; add a0,a0,8 ; srl ; add ;
     lbu shadow(cfg + 16 lv0 + 8) ; bnez *)
  zstep. zstep. rewrite (shl4_mul lv0) by lia. zstep. zstep.
  remember (AddrA.d_configuration_table + 16 * lv0) as cb0 eqn:Ecb0 in *. zstep. zstep. zstep.
  rewrite (cfg_shc8 cb0 lv0 Ecb0) by lia. cfg_shv. sh_rd SZC (2 * lv0 + 1). zstep. zstep. if_false.
  (* sll a5,a1,4 ; add a4,a4,a5 ; add a4,a4,8 ; srl ; add ; lbu shadow(cfg + 16 lvl + 8) ; bnez *)
  zstep. rewrite (shl4_mul lvl) by lia. zstep.
  remember (AddrA.d_configuration_table + 16 * lvl) as cb1 eqn:Ecb1 in *. zstep. zstep. zstep.
  rewrite (cfg_shc8 cb1 lvl Ecb1) by lia. cfg_shv. sh_rd SZC (2 * lvl + 1). zstep. zstep. if_false.
  (* ld a0 = cfg[s->level].func ; ld a4 = cfg[level].func ; beq a0,a4 *)
  replace (AddrA.d_configuration_table + (16 * lv0 + 8)) with (cb0 + 8) in R0 by (rewrite Ecb0; lia).
  replace (AddrA.d_configuration_table + (16 * lvl + 8)) with (cb1 + 8) in R1 by (rewrite Ecb1; lia).
  zstep. zstep. zstep.
  destruct (Z.eq_dec (DeflPremA.cfg_funcA lv0) (DeflPremA.cfg_funcA lvl)) as [EF|EF].
  - rewrite EF, eqb_lit_eqA. apply KE; [reflexivity | exact EF].
  - rewrite (ZdParamsA1.eqb_lit_neqA (DeflPremA.cfg_funcA lv0) (DeflPremA.cfg_funcA lvl)) by lia.
    apply KC. right. exact EF.
Qed.

End Walk.
