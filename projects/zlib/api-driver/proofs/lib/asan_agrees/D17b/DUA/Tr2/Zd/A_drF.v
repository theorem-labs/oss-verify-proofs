(* reloc14 c929d3d2322182007d4c5f7850ca343f *)
(*                        (                     , for           ): the r2 port of         D17b/DUA/Zd/A_drF.v (replay 0)
   to D17b/DUA/Tr2/Zd/A_drF.v, from           's base relabel/e12x          (relabel_a1 + repath_a1). Statements as the
   base. Proof only: the configuration table's decimal address in adr_lm2 is AddrA.d_configuration_table (   ), and
   A_dkitF's cfg_shc_* (RETARGET r1: right side shadow_of AddrA.d_configuration_table + 2 * l) are followed by cfg_shv,
   which brings that side to the computed form of SZC;      speed: clear-sets for the shadow bounds and nshz_al side
   goals, adr_lm1's head store split by the head's memory case and its side of pv, lm2_ms inlined one line per
   sentence. *)
(*              (ASan deflate,                      item 5): the walks of DUA/Zd/A_drStmt's deflateReset pieces on the
   set-16 dsl ASan image in the footprint form, with their shadow checks. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_drStmt A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

(** the table's entries are u16 *)
Lemma cfgA_bounds : forall lv, 0 <= lv <= 9 ->
  0 <= cfgA_good lv < 2 ^ 16 /\ 0 <= cfgA_lazy lv < 2 ^ 16 /\ 0 <= cfgA_nice lv < 2 ^ 16 /\ 0 <= cfgA_chain lv < 2 ^ 16.
Proof.
  intros lv H.
  assert (HIN : In lv [0; 1; 2; 3; 4; 5; 6; 7; 8; 9]).
  { destruct (Z.eq_dec lv 0) as [->|N0]; [cbn; tauto|]. destruct (Z.eq_dec lv 1) as [->|N1]; [cbn; tauto|].
    destruct (Z.eq_dec lv 2) as [->|N2]; [cbn; tauto|]. destruct (Z.eq_dec lv 3) as [->|N3]; [cbn; tauto|].
    destruct (Z.eq_dec lv 4) as [->|N4]; [cbn; tauto|]. destruct (Z.eq_dec lv 5) as [->|N5]; [cbn; tauto|].
    destruct (Z.eq_dec lv 6) as [->|N6]; [cbn; tauto|]. destruct (Z.eq_dec lv 7) as [->|N7]; [cbn; tauto|].
    destruct (Z.eq_dec lv 8) as [->|N8]; [cbn; tauto|]. assert (lv = 9) by lia. subst lv. cbn; tauto. }
  destruct HIN as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]];
    unfold cfgA_good, cfgA_lazy, cfgA_nice, cfgA_chain; cbn; lia.
Qed.

Section Walk.
Context {rc : runConstT}.

Lemma adrA_enter_ok : adrA_enter.
Proof.
  unfold adrA_enter.
  intros RNG F fc sp lo pv Q m x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
    x27 x28 x29 x30 x31 LO SP16 SPH SPL RIMG RSTK ST MI RT K.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DR, A_DR_RA, A_DRK, drA_frame in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* addi sp,-32 ; the 4 saves ; auipc ; ld GOT ; ld s1 = SHB ; mv s0,a0 ; jal deflateResetKeep *)
  zstep. carve_frame 48%nat ST. do 5 zstep. do 5 zstep.
  pose proof (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) as RT1.
  replace (sp + -48) with (sp - 48) in * by lia.
  eapply K; try eassumption. eexists; exact FR.
Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
(*             r2 port: A_dkitF's cfg_shc_* now end in shadow_of AddrA.d_configuration_table + 2 * l (the 11-15 text had
   the decimal shadow); bring it to the computed form adr_lm2 gives the table's shadow fact SZC *)
Local Ltac cfg_shv :=
  unfold shadow_of, SHB;
  let v := eval vm_compute in (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) in
  change (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) with v.

(** + 0x28 with Z_OK to the call of __asan_memset(head, 0, 2 * (hash_size - 1)) (U: dr_lm1) *)
Lemma adr_lm1 : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S hd hs wsz : Z)
    (Q : machine_state -> Prop) (m : mem) (jws jih jhl : word)
    (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  drA_geo sp lo pv S hd hs -> drA_fp RNG sp pv S hd hs ->
  stk psegs m lo (sp - 48) -> mem_inv psegs m ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] ->
  rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 wsz)] -> rw_cells psegs m (S + 104) [C8 jws] ->
  rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 hd); C4 jih; C4 (Z_to_bv 64 hs)] ->
  rw_cells psegs m (hd + 2 * (hs - 1)) [C2 jhl] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 -> shz0 psegs m hd (2 * hs) ->
  0 <= wsz < 2 ^ 31 -> 256 <= hs <= 65536 ->
  (forall (m1 : mem) (a3 a4 : word),
     munch [(S + 104, S + 112); (hd + 2 * (hs - 1), hd + 2 * hs)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
     stk psegs m1 lo (sp - 48) ->
     rw_cells psegs m1 (S + 104) [C8 (Z_to_bv 64 (2 * wsz))] ->
     rw_cells psegs m1 (hd + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 (A_DR + 0xf4)) (Z_to_bv 64 (sp - 48)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 5928))
                (Z_to_bv 64 SHB)
                (Z_to_bv 64 hd) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3 a4 y15 y16 y17
                (Z_to_bv 64 S) (Z_to_bv 64 0) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.A6A_ASAN_MEMSET) fc None m1 (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR y1 (Z_to_bv 64 (sp - 48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 SHB) (Z_to_bv 64 0) y11 y12 y13 y14
             y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 A_DR_RA) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S hd hs wsz Q m jws jih jhl y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21
    y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 GEO FP ST MI CST CW CWS CH CHL SZP SZS SZH WSR HSR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & H0 & H8 & HM & HA & PS & HS & HP
                   & SI & PI & HI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RH & RHS & RCS & RWIN).
  unfold A_DR, A_DR_RA in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, HM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (HR : 0 < hd /\ hd + 2 * hs <= 2 ^ 47) by (clear - H0 HM; lia).
  unfold shz0 in SZP, SZS, SZH. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PVR; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S8 SR; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, SZH, RPVS, RSS, RHS. unfold SHB in SZP, SZS, SZH, RPVS, RSS, RHS.
  unfold shadow_of, SHB.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (NH := nshz hd (2 * hs)) in *.
  assert (HNH : Z.of_nat (length (repeat (Z_to_bv 8 0) NH)) = (2 * hs + 7) / 8).
  { rewrite repeat_length. subst NH. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    clear - H8 HR HSR.   (*                  speed (2.21 s u) *)
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVH := Z.shiftr hd 3 + 2147450880) in *.
  assert (ESVH : id (SVH = Z.shiftr hd 3 + 2147450880)) by reflexivity. clearbody SVH.
  (*                  speed: each bound from its own range fact only (2.7 / 2.7 / 3.0 s u over the whole context) *)
  assert (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (clear - ESVP PVR; unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (clear - ESVS SR; unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SVHB : 2147450880 <= SVH /\ SVH + (2 * hs + 7) / 8 <= 17594333495296)
    by (clear - ESVH HR HSR; unfold id in ESVH; rewrite ESVH, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  (* lia splits every disjunction in sight: hide them; each store unhides the ones its transports need *)
  hide PVM. hide PVA. hide SM. hide SA. hide HM. hide HA. hide PS. hide HS. hide HP.
  pose proof (munch_refl [(S + 104, S + 112); (hd + 2 * (hs - 1), hd + 2 * hs)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* zlib 1.4: bnez a0 (not taken: Z_OK) *)
  zstep. if_false.
  (* + 0x44: add a1,s0,56 ; srl ; add ; lbu shadow(pv + 56) ; bnez ; ld s0,0(a1) = S *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep.
  (* add a1,s0,80 ; srl ; add ; lb shadow(S + 80) ; bnez *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a1,s0,104 ; srl ; add ; lbu shadow(S + 104) ; bnez ; lwu w_size ; add a1,s0,120 ; slli ; sd window_size *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 104) 13. sh_rd SZS 13. zstep. zstep. if_false.
  zstep. zstep. zstep. rewrite (zx32_dbl wsz) by lia. unfold id in PS, HS, SM. zstep. hide PS. hide HS. hide SM.
  (* + 0x94: srl a2,a1,3 ; add ; lbu shadow(S + 120) ; bnez ; add a2,s0,132 ; srl a1,a2,3 ; add ; lb shadow(S + 132) ;
     ld a1 = head ; bnez ; mv s2,a0 ; lw a0 = hash_size ; addi -1 ; slli 32 ; srli 31 ; add a0,a1,a0 *)
  zstep. zstep. sh_atx ESVS SVS S (S + 120) 15. sh_rd SZS 15. zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 132) 16. sh_rd SZS 16. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep. zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep. zstep.
  rewrite (lsl32_mod_srl31 hs) by lia.
  (* srl a3,a0,3 ; add a3,a3,s1 ; lb shadow(head + 2 (hs - 1)) ; bnez *)
  assert (HNH' : Z.of_nat NH = (2 * hs + 7) / 8) by (rewrite <- HNH, repeat_length; reflexivity).
  zstep. zstep.
  replace (Z.shiftr (hd + 2 * (hs - 1)) 3 + 2147450880) with (SVH + (2 * (hs - 1)) / 8)
    by (symmetry; unfold id in ESVH; apply (shb_offg hd); [lia | lia | exact ESVH | lia]).
  sh_rd SZH ((2 * (hs - 1)) / 8). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* srl a2,a2,32 ; sh zero,0(a0) ; slli a2,a2,1 ; mv a0,a1 ; li a1,0 ; jal __asan_memset; the store address as one
     atom (the step engine splits a sum at its last +; U: dr_lm1) *)
  (* zlib 1.4: lui a3,1 ; srl a2,a2,32 ; sh zero,0(a0) ; addw s0,a3,1832 ; add s0,s2,s0 = S + 5928 ; slli ; mv ; li ;
     jal __asan_memset *)
  zstep. zstep. remember (hd + 2 * (hs - 1)) as ha eqn:Eha in *. unfold id in HP, HS, HM.
  (*                  speed: the store's transports split HP, HS and HM in every lia (2.83 s u); split the head's
     LowMem / HighMem case and its side of pv first (1.8 s u per store with HM alone), one store per sentence *)
  destruct HM as [HM | HM]; destruct HP as [HP | HP].
  1: zstep.
  2: zstep.
  3: zstep.
  4: zstep.
  all: subst ha.
  all: hide HP. all: hide HS. all: hide HM.
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
  all: rewrite (m32_dbl hs) by lia.
  all: eapply K; eassumption.
Qed.

(** one level's row: the four configuration_table reads (shadow byte kc of the table) into the state, then the match
    state, the epilogue and the return *)
Local Ltac lm2_row SZC SZS ESVS SVS S kc :=
  (* auipc ; slli a0,a0,4 ; addi a1 = configuration_table ; add a1,a1,a0 ; addi a0,a1,2 ; srl ; add ; lb shadow(cfg + 2) ;
     bnez *)
  zstep; zstep; zstep; zstep; zstep; zstep; zstep; sh_rd SZC kc; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false;
  (* add a2,s0,192 ; srl ; add ; lb shadow(S + 192) ; lhu max_lazy ; mv a0,s2 ; bnez ; sw *)
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 192) 24; sh_rd SZS 24; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; zstep; zstep; if_false; zstep;
  (* srl a2,a1,3 ; add ; lb shadow(cfg) ; bnez ; add a2,s0,204 ; srl ; add ; lb shadow(S + 204) ; lhu good ; bnez ; sw *)
  zstep; zstep; sh_rd SZC kc; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 204) 25; sh_rd SZS 25; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; zstep; if_false; zstep;
  (* addi a2,a1,4 ; srl ; add ; lb shadow(cfg + 4) ; bnez ; add a3,s0,208 ; srl ; add ; lb shadow(S + 208) ; lhu nice ;
     bnez ; sw *)
  zstep; zstep; zstep; sh_rd SZC kc; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 208) 26; sh_rd SZS 26; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; zstep; if_false; zstep;
  (* addi a1,a1,6 ; srl ; add ; lb shadow(cfg + 6) ; bnez ; add a2,s0,188 ; srl ; add ; lb shadow(S + 188) ; lhu chain ;
     bnez ; sw *)
  zstep; zstep; zstep; sh_rd SZC kc; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 188) 23; sh_rd SZS 23; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; zstep; if_false; zstep.

(** the match state after the row: strstart, block_start, lookahead, insert, prev_length, match_length,
    match_available, ins_h *)
Local Ltac lm2_ms SZS ESVS SVS S :=
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 172) 21; sh_rd SZS 21; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 152) 19; sh_rd SZS 19; zstep; zstep; if_false; zstep;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 180) 22; sh_rd SZS 22; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep;
  zstep; zstep; zstep;
  first [sh_atx ESVS SVS S (S + 5932) 741 | sh_atx ESVS SVS S (S + 5928 + 4) 741]; sh_rd SZS 741; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 184) 23; sh_rd SZS 23; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep; zstep; zstep;
  zstep; zstep; sh_atx ESVS SVS S (S + 160) 20; sh_rd SZS 20; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 168) 21; sh_rd SZS 21; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep;
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 128) 16; sh_rd SZS 16; zstep;
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
  zstep; if_false; zstep.

(** + 0xfc (back from __asan_memset) to the return: the configuration_table row of the level, the match state
    (U: dr_lm2) *)
Lemma adr_lm2 : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S hd hs lv : Z)
    (Q : machine_state -> Prop) (m : mem) (bs ml pm ma ss msx la pl mc mlz st gm nm jih jins jmt jsl : word)
    (x1 x8 x9 x18 x19 y3 y4 y5 y6 y7 a1 a2 a3 a4 a5 a6 a7 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6 : word),
  drA_geo sp lo pv S hd hs -> drA_fp RNG sp pv S hd hs ->
  stk psegs m lo (sp - 48) -> mem_inv psegs m -> drA_frame sp m x1 x8 x9 x18 x19 ->
  rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 hd); C4 jih; C4 (Z_to_bv 64 hs)] ->
  rw_cells psegs m (S + 152) (drA_ms bs ml pm ma ss msx la pl mc mlz (Z_to_bv 64 lv) st gm nm) ->
  rw_cells psegs m (S + 5928) [C4 jmt; C4 jins] -> rw_cells psegs m (S + 5960) [C4 jsl] ->
  ro_cells psegs m (AddrA.d_configuration_table + 16 * lv) (cfgA_row lv) ->
  shz0 psegs m S 5968 -> shz0 psegs m AddrA.d_configuration_table 160 ->
  0 <= lv <= 9 ->
  (forall (m' : mem) (z11 z12 z13 z14 z15 z16 z17 : word),
     munch [(S + 128, S + 132); (S + 152, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964)] m m' ->
     wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
     rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 hd); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 hs)] ->
     rw_cells psegs m' (S + 152)
       (drA_ms (Z_to_bv 64 0) (Z_to_bv 64 2) pm (Z_to_bv 64 0) (Z_to_bv 64 0) msx (Z_to_bv 64 0) (Z_to_bv 64 2)
               (Z_to_bv 64 (cfgA_chain lv)) (Z_to_bv 64 (cfgA_lazy lv)) (Z_to_bv 64 lv) st
               (Z_to_bv 64 (cfgA_good lv)) (Z_to_bv 64 (cfgA_nice lv))) ->
     rw_cells psegs m' (S + 5928) [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ->
     rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
     evtF psegs RNG Q
       (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 z16 z17
                x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6)
           F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 (A_DR + 0xf4)) (Z_to_bv 64 (sp - 48)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 5928))
             (Z_to_bv 64 SHB)
             (Z_to_bv 64 hd) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6)
        F (Z_to_bv 64 (A_DR + 0xf4)) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S hd hs lv Q m bs ml pm ma ss msx la pl mc mlz st gm nm jih jins jmt jsl x1 x8 x9 x18 x19 y3 y4 y5 y6
    y7 a1 a2 a3 a4 a5 a6 a7 y20 y21 y22 y23 y24 y25 y26 y27 t3 t4 t5 t6 GEO FP ST MI FR CH CM CI CSL CT SZS SZC LVR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & H0 & H8 & HM & HA & PS & HS & HP
                   & SI & PI & HI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RH & RHS & RCS & RWIN).
  unfold A_DR, drA_frame, drA_ms, cfgA_row in *. destruct FR as (jf & FR).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, HM.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  (* lm2 touches only S: drop the pv / head facts, whose disjunctions every lia would split *)
  clear PVM PVA PS HS HP HM HA PV0 PV8 H0 H8 RPV RPVS RH RHS RWIN.
  unfold shz0 in SZS, SZC. rewrite (nshz_al S 5968) in SZS by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrA.d_configuration_table 160) in SZC by (vm_compute; try reflexivity; discriminate).
  change (Z.to_nat (5968 / 8)) with 746%nat in SZS. change (Z.to_nat (160 / 8)) with 20%nat in SZC.
  unfold shadow_of in SZS, SZC, RSS, RCS. unfold SHB in SZS, SZC, RSS, RCS.
  let v := eval vm_compute in (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) in
    change (Z.shiftr AddrA.d_configuration_table 3 + 2147450880) with v in SZC, RCS.
  unfold shadow_of, SHB.
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN20 : Z.of_nat (length (repeat (Z_to_bv 8 0) 20)) = 20) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(S + 128, S + 132); (S + 152, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* zlib 1.4: add a0,s0,32 ; srl ; add ; lb shadow(S + 5960) ; bnez ; sw zero,32(s0) = slid *)
  zstep. zstep. zstep.
  first [sh_atx ESVS SVS S (S + 5960) 745 | sh_atx ESVS SVS S (S + 5928 + 32) 745]. sh_rd SZS 745. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
  (* zlib 1.4: srl a0,s0,3 ; add ; lb shadow(S + 5928) ; bnez ; sw zero,0(s0) = matches *)
  zstep. zstep. sh_atx ESVS SVS S (S + 5928) 741. sh_rd SZS 741. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep.
  (* add a1,s2,196 ; srl ; add ; lb shadow(S + 196) ; mv a0,s3 ; bnez ; lw level *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep. rewrite (sx32_small lv) by lia.
  (* auipc ; slli a0,a0,4 ; addi a1 = configuration_table ; add a1,a1,a0 ; addi a0,a1,2 ; srl ; add ;
     lb shadow(cfg + 16 lv + 2) ; bnez *)
  zstep. zstep. rewrite (shl4_mul lv) by lia. zstep. zstep.
  remember (AddrA.d_configuration_table + 16 * lv) as cb eqn:Ecb in *. zstep. zstep. zstep.
  rewrite (cfg_shc_d cb lv 2 Ecb) by lia. cfg_shv. sh_rd SZC (2 * lv). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a3,s2,192 ; srl ; add ; lb shadow(S + 192) ; lhu max_lazy ; bnez ; sw (zlib 1.4: no mv here) *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 192) 24. sh_rd SZS 24. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  (* srl a2,a1,3 ; add ; lb shadow(cfg + 16 lv) ; bnez *)
  zstep. zstep. rewrite (cfg_shc_0 cb lv Ecb) by lia. cfg_shv. sh_rd SZC (2 * lv). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a2,s0,204 ; srl ; add ; lb shadow(S + 204) ; lhu good ; bnez ; sw *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 204) 25. sh_rd SZS 25. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  (* addi a2,a1,4 ; srl ; add ; lb shadow(cfg + 16 lv + 4) ; bnez *)
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lv 4 Ecb) by lia. cfg_shv. sh_rd SZC (2 * lv). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a3,s0,208 ; srl ; add ; lb shadow(S + 208) ; lhu nice ; bnez ; sw *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 208) 26. sh_rd SZS 26. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  (* addi a1,a1,6 ; srl ; add ; lb shadow(cfg + 16 lv + 6) ; bnez *)
  zstep. zstep. zstep. rewrite (cfg_shc_d cb lv 6 Ecb) by lia. cfg_shv. sh_rd SZC (2 * lv). zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
  (* add a2,s0,188 ; srl ; add ; lb shadow(S + 188) ; lhu chain ; bnez ; sw *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 188) 23. sh_rd SZS 23. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. zstep. if_false. zstep.
  (* the match state: lm2_ms's text inlined, one of its lines per sentence (                 speed: 6.82 s u as one
     sentence) *)
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 172) 21; sh_rd SZS 21; zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep; if_false; zstep.
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 152) 19; sh_rd SZS 19; zstep; zstep; if_false; zstep.
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 180) 22; sh_rd SZS 22; zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep; if_false; zstep.
  zstep; zstep; zstep.
  first [sh_atx ESVS SVS S (S + 5932) 741 | sh_atx ESVS SVS S (S + 5928 + 4) 741]; sh_rd SZS 741; zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep; if_false; zstep.
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 184) 23; sh_rd SZS 23; zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep; if_false; zstep; zstep; zstep.
  zstep; zstep; sh_atx ESVS SVS S (S + 160) 20; sh_rd SZS 20; zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep; if_false; zstep.
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 168) 21; sh_rd SZS 21; zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep; if_false; zstep.
  zstep; zstep; zstep; sh_atx ESVS SVS S (S + 128) 16; sh_rd SZS 16; zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep; if_false; zstep.
  (* the 4 restores ; addi sp,32 ; ret *)
  do 6 zstep. release_frame FR ST sp. zstep.
  replace (sp - 48 + 48) with sp by lia.
  pose proof (cfgA_bounds lv LVR) as (BG & BL & BN & BC).
  rewrite (zx16_small (cfgA_good lv)), (zx16_small (cfgA_lazy lv)), (zx16_small (cfgA_nice lv)),
    (zx16_small (cfgA_chain lv)) in CM by lia.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact CH | exact CM | exact CI | exact CSL].
Qed.

End Walk.
