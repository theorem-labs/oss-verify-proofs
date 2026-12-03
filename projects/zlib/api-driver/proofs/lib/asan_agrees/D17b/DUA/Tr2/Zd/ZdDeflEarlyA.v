(* reloc14 e9a3f275dce0d639122a07ac7226709c *)
(* pc-inflate (ASan deflate's early returns, W4b part (c),          ,           ): deflate()'s ERR_RETURN exits on the
   set-17 dsl ASan image, extending             's ZdDeflZtA prefix (the frame, deflateStateCheck inline, flush <= 5):
   [adz_e12A] status FINISH with flush <> Z_FINISH (Z_STREAM_ERROR, + 0x1c0) and avail_out = 0 (Z_BUF_ERROR,
   + 0x418), each storing z_errmsg's entry into strm->msg and returning through the epilogue (+ 0x29f0). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflZtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

(** z_errmsg's entries ERR_RETURN reads: [Z_STREAM_ERROR] (index 4) and [Z_BUF_ERROR] (index 7) *)
Definition ZMSG_SE : Z := AddrA.d_zutil____str__4.   (* r2: z_errmsg + 32 holds zutil.c .str.4 (checked in the r2 ELF) *)
Definition ZMSG_BE : Z := AddrA.d_zutil____str__7.   (* r2: z_errmsg + 56 holds zutil.c .str.7 *)

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section Walk.
Context {rc : runConstT}.

(** the RELRO page stays unwritten across writes that miss it *)
Lemma relro_munchP : forall W (m m' : mem), DeflPremA.relro_noneA m -> munch W m m' ->
  (forall i, ABase.ARELRO_LO <= i < ABase.ARELRO_HI -> outside W i) -> DeflPremA.relro_noneA m'.
Proof.
  intros W m m' HR MU HW i Hi. rewrite MU; [exact (HR i Hi)|].
  rewrite Mem.wa_unsigned by (unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; lia). exact (HW i Hi).
Qed.

(** bne / beq on two small different values (ZdParamsA1.eqb_lit_neqA, word for word) *)
Lemma eqb_neqE : forall x y, -2 ^ 63 <= x < 2 ^ 63 -> -2 ^ 63 <= y < 2 ^ 63 -> x <> y ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof. intros x y Hx Hy N. unfold bv_eqb. rewrite !unsigned_lit_wrap. apply Z.eqb_neq. Z.div_mod_to_equations. lia. Qed.

(** an 8-byte read inside the RELRO page reads the ROM, in the loader's form *)
Lemma relro_ovP : forall (m : mem) a v, DeflPremA.relro_noneA m -> ABase.ARELRO_LO <= a -> a + 8 <= ABase.ARELRO_HI ->
  rdn psegs (fun _ => None) (Z_to_bv 64 a) 8 = Some (Z_to_le_bytes 8 v) ->
  ov_read_bytes psegs m (Z_to_bv 64 a) 8 = Some (Z_to_le_bytes 8 v).
Proof.
  (*                    by conversion, not by `rewrite`: relro_rdnA speaks of `rdn Segs6a.s6a_segs m (SymEx2Expr.zw a)`,
     this goal of `rdn psegs m (Z_to_bv 64 a)` (c76: the rewrite found no subterm) *)
  intros m a v HR H1 H2 E. rewrite ov_rdn. exact (eq_trans (DeflPremA.relro_rdnA m a HR H1 H2) E).
Qed.

(** pose the RELRO read [a] = [v] at the walk's current memory (the one MU ends at) *)
Local Ltac relro_rd a v :=
  lazymatch goal with
  | HR : DeflPremA.relro_noneA ?m0, MU : munch _ ?m0 ?M |- _ =>
      let H := fresh "HRO" in
      pose proof (relro_munchP _ m0 M HR MU
                    ltac:(intros i Hi; cbn [outside]; unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi;
                          repeat split; first [exact I | lia])) as H;
      let G := fresh "RRD" in
      pose proof (relro_ovP M a v H ltac:(unfold ABase.ARELRO_LO; lia) ltac:(unfold ABase.ARELRO_HI; lia)
                    ltac:(etransitivity; [vm_compute; reflexivity|]; f_equal;
                          apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity)) as G;
      clear H
  end.

(** the classes: E1 = FINISH at a flush other than Z_FINISH; E2 = not E1 and no room; R = not E1 / E2, nothing
    pending, no input, flush <> Z_FINISH and RANK(flush) <= RANK(last_flush); FIN = not E1 / E2, nothing pending,
    input, FINISH (so flush = Z_FINISH) *)
Definition adz_e1 (st flush : Z) : bool := (st =? 666) && negb (flush =? 4).
Definition adz_e2 (st flush ao : Z) : bool := negb (adz_e1 st flush) && (ao =? 0).
Definition adz_cls (st flush ai ao lf pend : Z) : Prop :=
  adz_e1 st flush = true \/ adz_e2 st flush ao = true
  \/ (adz_e1 st flush = false /\ adz_e2 st flush ao = false /\ pend = 0 /\ ai = 0 /\ flush <> 4
      /\ Deflate.RANK flush <= Deflate.RANK lf)
  \/ (adz_e1 st flush = false /\ adz_e2 st flush ao = false /\ pend = 0 /\ ai <> 0 /\ st = 666).

(** the post the four classes share: strm->msg := z_errmsg's entry (Z_STREAM_ERROR for E1, else Z_BUF_ERROR), R / FIN
    also last_flush := flush, the frame written. [adz_e12A]: E1 / E2 (ZdDeflEarlyRA: R / FIN) *)
Lemma adz_e12A : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st flush ni ai no ao lf pend : Z) (ma : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  ZdDeflZtA.adzA_geo sp lo pv S -> ZdDeflZtA.adzA_fp RNG sp pv S ->
  rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
  stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  rw_cells psegs m pv [C8 (Z_to_bv 64 ni); C4 (Z_to_bv 64 ai)] ->
  rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 no); C4 (Z_to_bv 64 ao)] ->
  rw_cells psegs m (pv + 48) [C8 ma] ->
  rw_cells psegs m (S + 40) [C8 (Z_to_bv 64 pend)] -> rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 lf)] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 -> shz0 psegs m AddrA.d_z_errmsg 80 -> DeflPremA.relro_noneA m ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> 0 <= flush <= 5 ->
  0 <= ni < 2 ^ 64 -> 0 <= ai < 2 ^ 31 -> 0 < no < 2 ^ 64 -> 0 <= ao < 2 ^ 31 -> (ai <> 0 -> ni <> 0) ->
  0 <= pend < 2 ^ 64 -> -2 <= lf <= 5 ->
  adz_e1 st flush = true \/ adz_e2 st flush ao = true ->
  (*                  , zlib 1.4 image: deflate's early part also writes t1 (x6: `add t1,a3,s2` at + 0x15c, the shadow
     address of strm->avail_in), so the exit state's x6 is a fresh [y6] (1.3.1 kept x6) *)
  (forall (m' : mem) (y5 y6 y11 y12 y13 y14 y15 y16 y17 : word),
     munch [(sp - 352, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rt_cellsA m' -> stk psegs m' lo sp ->
     rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 (if adz_e1 st flush then ZMSG_SE else ZMSG_BE))] ->
     rw_cells psegs m' (S + 76)
       [C4 (Z_to_bv 64 (if adz_e1 st flush || adz_e2 st flush ao then lf else flush))] ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 x7 x8 x9
               (Z_to_bv 64 (if adz_e1 st flush then -2 else -5)) y11 y12 y13 y14
               y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 flush) x12
             x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrA.f_deflate) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st flush ni ai no ao lf pend ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP RIS ST MI RT ZS SC CIN COUT CMSG CPEND CLF
    SZP SZS SZE HRO ZA ZF SOK FLR NIR AIR NOR AOR NIZ PDR LFR CLS KX.
  unfold adz_e2, adz_e1 in CLS. unfold adz_e2, adz_e1 in KX. hide CLS.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  hide PVA. hide SA. hide PS.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  (* r2 port: the image shadow premise as numerals, the form the 11-15 walk saw *)
  let a := eval vm_compute in (shadow_of AddrA.img_lo) in
  let b := eval vm_compute in (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) in change (rng RNG a b) in RIS.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  hide PVM. hide SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS, SZE. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrA.d_z_errmsg 80) in SZE by (clear; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  change (Z.to_nat (80 / 8)) with 10%nat in SZE.
  unfold shadow_of in SZP, SZS, SZE, RPVS, RSS. unfold SHB in SZP, SZS, SZE, RPVS, RSS, SHV.
  let zs := eval vm_compute in (Z.shiftr AddrA.d_z_errmsg 3 + 2147450880) in
  change (Z.shiftr AddrA.d_z_errmsg 3 + 2147450880) with zs in SZE.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 10)) = 10) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
  pose proof (munch_refl [(sp - 352, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* zlib 1.4 image (deflate at [a1115]): addi sp,-336 (352 carved: adzA_geo's bound) ; the 13 saves ; mv a2,a0 ;
     li a0,-2 ; bnez a2 (taken). At 1.4 SHB lives in s2 (x18), not s5 *)
  zstep. carve_frame 352%nat ST. unhide PVA. unhide SA.
  (* the 13 saves, one sentence each (     per-sentence gate; was do 13 zstep, 18.6 s u in one sentence) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  hide PVA. hide SA.
  zstep. zstep. zstep. brF_t K0. clear K0.
  (* auipc ; ld GOT ; ld s5 = SHB ; add a3,a2,64 ; srl ; add ; lbu shadow(pv + 64) ; beqz ; ld zalloc ; bnez *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_true. zstep. zstep. brF_t K1. clear K1.
  (* add a3,a2,72 ; srl ; add ; lbu shadow(pv + 72) ; beqz ; ld zfree ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_true. zstep. zstep. brF_t K2. clear K2.
  (* add s7,a2,56 ; srl s0 ; add s0 ; lbu shadow(pv + 56) ; beqz ; ld state ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_true. zstep. zstep. brF_t K3. clear K3.
  (* srl a4,a3,3 ; add ; lbu shadow(S) ; beqz ; ld state->strm ; beq a4,a2 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_true. zstep. zstep. brF_t K4. clear K4.
  (* add a3,a3,8 ; srl ; add ; lb shadow(S + 8) ; beqz ; lw status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_true. zstep. rewrite (sx32_small st) by lia.
  assert (LT5 : bv_ltu (Z_to_bv 64 5) (Z_to_bv 64 flush) = false).
  { destruct (bv_ltu (Z_to_bv 64 5) (Z_to_bv 64 flush)) eqn:E; [| reflexivity].
    apply (ZdDeflZtA.ltu_cZ 5 flush ltac:(lia) ltac:(lia)) in E. lia. }
  (* + 0x11c, once for every status the check accepts (a4 / a5 hold the test's scratch) *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a4' a5' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -336)) x3 x4 x5 x6 x7 (Z_to_bv 64 (SVP + 7)) x9 (Z_to_bv 64 (-2))
                 (Z_to_bv 64 flush) (Z_to_bv 64 pv) (Z_to_bv 64 st) a4' a5' x16 x17 (Z_to_bv 64 2147450880) x19 x20
                 x21 x22 (Z_to_bv 64 (pv + 56)) x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrA.f_deflate + 0x11c)) fc None M0 (seg_rom psegs)))
  end.
  { intros a4' a5'.
    (* li a3,5 ; bgeu a3,a1 (taken: flush <= 5) ; lbu shadow(pv + 56) ; beqz *)
    zstep. zstep. rewrite LT5. cbn [negb]. sh_rd SZP 7. zstep. zstep. if_true.
    (* add t0,a2,24 ; srl ; add s2 ; lbu shadow(pv + 24) ; beqz ; ld next_out ; beqz (not taken) *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 24) 3. sh_rd SZP 3. zstep. zstep. if_true.
    zstep. zstep. brF_f K7. clear K7.
    (* add a6,a2,8 ; srl ; add a7 ; lb shadow(pv + 8) ; ld s11 = state ; beqz ; lw avail_in ; beqz *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. sh_rd SZP 1. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. zstep. if_true. zstep. rewrite (sx32_small ai) by lia.
    destruct (Z.eq_dec ai 0) as [AI0|AI0];
      [ zstep; brF_t K8; clear K8
      | zstep; brF_f K8; clear K8;
        (* srl a3,a2,3 ; add ; lbu shadow(pv) ; beqz ; ld next_in ; beqz (not taken) *)
        zstep; zstep; replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia);
        sh_rd SZP 0; zstep; zstep; if_true; zstep; zstep; brF_f K9; clear K9 ].
    (* + 0x194: add s1,s11,8 ; srl ; add s10 ; lb shadow(S + 8) ; beqz ; li a3,4 *)
    all: zstep; zstep; zstep; sh_atx ESVS SVS S (S + 8) 1; sh_rd SZS 1; zstep;
         replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
         zstep; if_true; zstep.
    (* beq a1,a3 (flush = Z_FINISH: + 0x218), else lw status ; li a5,666 ; bne (status <> 666: + 0x218) *)
    all: destruct (Z.eq_dec flush 4) as [F4|F4];
         [ zstep; brF_t K10; clear K10
         | zstep; brF_f K10; clear K10; zstep; rewrite (sx32_small st) by lia; zstep; zstep;
           destruct (Z.eq_dec st 666) as [E666|N666];
           [ subst st; brF_f K11; clear K11 | rewrite (eqb_neqE st 666) by lia; cbn [negb] ] ].
    (* r2 port: the walk's pc is a literal, so the E1 pc (deflate + 0x1c0) is tested by constr_eq on its vm_compute value
       (a sum in a pattern never matches); [match] falls through to the second branch when it differs *)
    (*      (               ): the 6-goal walk split per goal, in the original goal order, into short sentences;
       goals 2 and 5 are E1 (pc deflate + 0x1c0, + 0x1c0 path: auipc ; ld GOT ; lbu shadow(z_errmsg + 32) ; ...
       ld a2 = z_errmsg[4] ; sd a2,msg ; j), goals 1, 3, 4, 6 take + 0x218 (E2 at + 0x400 when avail_out = 0, the
       avail_out <> 0 case refused by the class); the first sentence of each goal checks its pc *)
    1: let pce1 := eval vm_compute in (AddrA.f_deflate + 0x1c0) in
       lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pcq) _ _ _ _) => tryif constr_eq pcq pce1 then fail else idtac end;
       match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
         replace ((s =? 666) && negb (fl =? 4)) with false in KX
           by (first [ rewrite F4; destruct (s =? 666); reflexivity
                     | rewrite (proj2 (Z.eqb_neq s 666) N666); reflexivity ])
       end;
       zstep; zstep; zstep; unhide PVA; unhide SA; zstep; hide PVA; hide SA.
    1: sh_atx ESVP SVP pv (pv + 32) 4; sh_rd SZP 4; zstep;
       replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
       zstep; if_true; zstep; rewrite (sx32_small ao) by lia; zstep.
    1: destruct (Z.eq_dec ao 0) as [AO0|AON];
       [ rewrite (proj2 (Z.eqb_eq ao 0) AO0) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
         brF_t K12; clear K12
       | rewrite (proj2 (Z.eqb_neq ao 0) AON) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
         (* avail_out <> 0 with E1 refused: not this lemma's class *)
         exfalso; unhide CLS; destruct CLS as [C|C];
         [ apply andb_prop in C as (C1 & C2); apply Z.eqb_eq in C1; apply negb_true_iff, Z.eqb_neq in C2; lia
         | apply andb_prop in C as (_ & C2); apply Z.eqb_eq in C2; lia ] ].
    1: zstep; relro_rd constr:(AddrA.a_deflate_3) constr:(AddrA.d_z_errmsg); zstep; zstep; zstep; zstep.
    1: change (bytes_le_to_Z (Z_to_le_bytes 8 AddrA.d_z_errmsg)) with AddrA.d_z_errmsg;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_z_errmsg)))
         with (Z_to_bv 64 AddrA.d_z_errmsg) by (vm_compute; reflexivity);
       let zs := eval vm_compute in (Z.shiftr AddrA.d_z_errmsg 3 + 2147450880) in
       replace (Z.shiftr (AddrA.d_z_errmsg + 56) 3 + 2147450880) with (zs + 7) by reflexivity;
       sh_rd SZE 7; zstep; zstep; if_true.
    1: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_true.
    1: relro_rd (AddrA.d_z_errmsg + 56) constr:(AddrA.d_zutil____str__7); zstep;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_zutil____str__7)))
         with (Z_to_bv 64 AddrA.d_zutil____str__7) by (vm_compute; reflexivity);
       unhide PVA; unhide PS; zstep; hide PVA; hide PS; zstep; zstep.
    2: let pce1 := eval vm_compute in (AddrA.f_deflate + 0x1c0) in
       lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pcq) _ _ _ _) => constr_eq pcq pce1 end;
       match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
         replace ((s =? 666) && negb (fl =? 4)) with true in KX
           by (rewrite (proj2 (Z.eqb_neq flush 4) F4); reflexivity)
       end;
       cbn [orb] in KX; cbv iota in KX.
    2: zstep; relro_rd constr:(AddrA.a_deflate_3) constr:(AddrA.d_z_errmsg); zstep; zstep; zstep; zstep.
    2: change (bytes_le_to_Z (Z_to_le_bytes 8 AddrA.d_z_errmsg)) with AddrA.d_z_errmsg;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_z_errmsg)))
         with (Z_to_bv 64 AddrA.d_z_errmsg) by (vm_compute; reflexivity);
       let zs := eval vm_compute in (Z.shiftr AddrA.d_z_errmsg 3 + 2147450880) in
       replace (Z.shiftr (AddrA.d_z_errmsg + 32) 3 + 2147450880) with (zs + 4) by reflexivity;
       sh_rd SZE 4; zstep; zstep; if_true.
    2: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_true.
    2: relro_rd (AddrA.d_z_errmsg + 32) constr:(AddrA.d_zutil____str__4); zstep;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_zutil____str__4)))
         with (Z_to_bv 64 AddrA.d_zutil____str__4) by (vm_compute; reflexivity);
       unhide PVA; unhide PS; zstep; hide PVA; hide PS; zstep.
    3: let pce1 := eval vm_compute in (AddrA.f_deflate + 0x1c0) in
       lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pcq) _ _ _ _) => tryif constr_eq pcq pce1 then fail else idtac end;
       match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
         replace ((s =? 666) && negb (fl =? 4)) with false in KX
           by (first [ rewrite F4; destruct (s =? 666); reflexivity
                     | rewrite (proj2 (Z.eqb_neq s 666) N666); reflexivity ])
       end;
       zstep; zstep; zstep; unhide PVA; unhide SA; zstep; hide PVA; hide SA.
    3: sh_atx ESVP SVP pv (pv + 32) 4; sh_rd SZP 4; zstep;
       replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
       zstep; if_true; zstep; rewrite (sx32_small ao) by lia; zstep.
    3: destruct (Z.eq_dec ao 0) as [AO0|AON];
       [ rewrite (proj2 (Z.eqb_eq ao 0) AO0) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
         brF_t K12; clear K12
       | rewrite (proj2 (Z.eqb_neq ao 0) AON) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
         (* avail_out <> 0 with E1 refused: not this lemma's class *)
         exfalso; unhide CLS; destruct CLS as [C|C];
         [ apply andb_prop in C as (C1 & C2); apply Z.eqb_eq in C1; apply negb_true_iff, Z.eqb_neq in C2; lia
         | apply andb_prop in C as (_ & C2); apply Z.eqb_eq in C2; lia ] ].
    3: zstep; relro_rd constr:(AddrA.a_deflate_3) constr:(AddrA.d_z_errmsg); zstep; zstep; zstep; zstep.
    3: change (bytes_le_to_Z (Z_to_le_bytes 8 AddrA.d_z_errmsg)) with AddrA.d_z_errmsg;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_z_errmsg)))
         with (Z_to_bv 64 AddrA.d_z_errmsg) by (vm_compute; reflexivity);
       let zs := eval vm_compute in (Z.shiftr AddrA.d_z_errmsg 3 + 2147450880) in
       replace (Z.shiftr (AddrA.d_z_errmsg + 56) 3 + 2147450880) with (zs + 7) by reflexivity;
       sh_rd SZE 7; zstep; zstep; if_true.
    3: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_true.
    3: relro_rd (AddrA.d_z_errmsg + 56) constr:(AddrA.d_zutil____str__7); zstep;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_zutil____str__7)))
         with (Z_to_bv 64 AddrA.d_zutil____str__7) by (vm_compute; reflexivity);
       unhide PVA; unhide PS; zstep; hide PVA; hide PS; zstep; zstep.
    4: let pce1 := eval vm_compute in (AddrA.f_deflate + 0x1c0) in
       lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pcq) _ _ _ _) => tryif constr_eq pcq pce1 then fail else idtac end;
       match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
         replace ((s =? 666) && negb (fl =? 4)) with false in KX
           by (first [ rewrite F4; destruct (s =? 666); reflexivity
                     | rewrite (proj2 (Z.eqb_neq s 666) N666); reflexivity ])
       end;
       zstep; zstep; zstep; unhide PVA; unhide SA; zstep; hide PVA; hide SA.
    4: sh_atx ESVP SVP pv (pv + 32) 4; sh_rd SZP 4; zstep;
       replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
       zstep; if_true; zstep; rewrite (sx32_small ao) by lia; zstep.
    4: destruct (Z.eq_dec ao 0) as [AO0|AON];
       [ rewrite (proj2 (Z.eqb_eq ao 0) AO0) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
         brF_t K12; clear K12
       | rewrite (proj2 (Z.eqb_neq ao 0) AON) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
         (* avail_out <> 0 with E1 refused: not this lemma's class *)
         exfalso; unhide CLS; destruct CLS as [C|C];
         [ apply andb_prop in C as (C1 & C2); apply Z.eqb_eq in C1; apply negb_true_iff, Z.eqb_neq in C2; lia
         | apply andb_prop in C as (_ & C2); apply Z.eqb_eq in C2; lia ] ].
    4: zstep; relro_rd constr:(AddrA.a_deflate_3) constr:(AddrA.d_z_errmsg); zstep; zstep; zstep; zstep.
    4: change (bytes_le_to_Z (Z_to_le_bytes 8 AddrA.d_z_errmsg)) with AddrA.d_z_errmsg;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_z_errmsg)))
         with (Z_to_bv 64 AddrA.d_z_errmsg) by (vm_compute; reflexivity);
       let zs := eval vm_compute in (Z.shiftr AddrA.d_z_errmsg 3 + 2147450880) in
       replace (Z.shiftr (AddrA.d_z_errmsg + 56) 3 + 2147450880) with (zs + 7) by reflexivity;
       sh_rd SZE 7; zstep; zstep; if_true.
    4: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_true.
    4: relro_rd (AddrA.d_z_errmsg + 56) constr:(AddrA.d_zutil____str__7); zstep;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_zutil____str__7)))
         with (Z_to_bv 64 AddrA.d_zutil____str__7) by (vm_compute; reflexivity);
       unhide PVA; unhide PS; zstep; hide PVA; hide PS; zstep; zstep.
    5: let pce1 := eval vm_compute in (AddrA.f_deflate + 0x1c0) in
       lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pcq) _ _ _ _) => constr_eq pcq pce1 end;
       match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
         replace ((s =? 666) && negb (fl =? 4)) with true in KX
           by (rewrite (proj2 (Z.eqb_neq flush 4) F4); reflexivity)
       end;
       cbn [orb] in KX; cbv iota in KX.
    5: zstep; relro_rd constr:(AddrA.a_deflate_3) constr:(AddrA.d_z_errmsg); zstep; zstep; zstep; zstep.
    5: change (bytes_le_to_Z (Z_to_le_bytes 8 AddrA.d_z_errmsg)) with AddrA.d_z_errmsg;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_z_errmsg)))
         with (Z_to_bv 64 AddrA.d_z_errmsg) by (vm_compute; reflexivity);
       let zs := eval vm_compute in (Z.shiftr AddrA.d_z_errmsg 3 + 2147450880) in
       replace (Z.shiftr (AddrA.d_z_errmsg + 32) 3 + 2147450880) with (zs + 4) by reflexivity;
       sh_rd SZE 4; zstep; zstep; if_true.
    5: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_true.
    5: relro_rd (AddrA.d_z_errmsg + 32) constr:(AddrA.d_zutil____str__4); zstep;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_zutil____str__4)))
         with (Z_to_bv 64 AddrA.d_zutil____str__4) by (vm_compute; reflexivity);
       unhide PVA; unhide PS; zstep; hide PVA; hide PS; zstep.
    6: let pce1 := eval vm_compute in (AddrA.f_deflate + 0x1c0) in
       lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pcq) _ _ _ _) => tryif constr_eq pcq pce1 then fail else idtac end;
       match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
         replace ((s =? 666) && negb (fl =? 4)) with false in KX
           by (first [ rewrite F4; destruct (s =? 666); reflexivity
                     | rewrite (proj2 (Z.eqb_neq s 666) N666); reflexivity ])
       end;
       zstep; zstep; zstep; unhide PVA; unhide SA; zstep; hide PVA; hide SA.
    6: sh_atx ESVP SVP pv (pv + 32) 4; sh_rd SZP 4; zstep;
       replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity);
       zstep; if_true; zstep; rewrite (sx32_small ao) by lia; zstep.
    6: destruct (Z.eq_dec ao 0) as [AO0|AON];
       [ rewrite (proj2 (Z.eqb_eq ao 0) AO0) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
         brF_t K12; clear K12
       | rewrite (proj2 (Z.eqb_neq ao 0) AON) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
         (* avail_out <> 0 with E1 refused: not this lemma's class *)
         exfalso; unhide CLS; destruct CLS as [C|C];
         [ apply andb_prop in C as (C1 & C2); apply Z.eqb_eq in C1; apply negb_true_iff, Z.eqb_neq in C2; lia
         | apply andb_prop in C as (_ & C2); apply Z.eqb_eq in C2; lia ] ].
    6: zstep; relro_rd constr:(AddrA.a_deflate_3) constr:(AddrA.d_z_errmsg); zstep; zstep; zstep; zstep.
    6: change (bytes_le_to_Z (Z_to_le_bytes 8 AddrA.d_z_errmsg)) with AddrA.d_z_errmsg;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_z_errmsg)))
         with (Z_to_bv 64 AddrA.d_z_errmsg) by (vm_compute; reflexivity);
       let zs := eval vm_compute in (Z.shiftr AddrA.d_z_errmsg 3 + 2147450880) in
       replace (Z.shiftr (AddrA.d_z_errmsg + 56) 3 + 2147450880) with (zs + 7) by reflexivity;
       sh_rd SZE 7; zstep; zstep; if_true.
    6: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_true.
    6: relro_rd (AddrA.d_z_errmsg + 56) constr:(AddrA.d_zutil____str__7); zstep;
       replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 AddrA.d_zutil____str__7)))
         with (Z_to_bv 64 AddrA.d_zutil____str__7) by (vm_compute; reflexivity);
       unhide PVA; unhide PS; zstep; hide PVA; hide PS; zstep; zstep.
    (* + 0x29d0 at 1.4: the 13 restores ; add sp,336 ; ret ; the continuation *)
    (* the 13 restores ; add sp,336 ; ret ; the continuation: one sentence per goal (each closes its goal) *)
    1: do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
         try (match goal with |- context [Z_to_bv 64 (?a + 352)] => replace (a + 352) with sp by lia end);
         try (match goal with |- context [Z_to_bv 64 (?a + 336)] => replace (a + 336) with sp by lia end);
         eapply KX; try eassumption;
         apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
    1: do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
         try (match goal with |- context [Z_to_bv 64 (?a + 352)] => replace (a + 352) with sp by lia end);
         try (match goal with |- context [Z_to_bv 64 (?a + 336)] => replace (a + 336) with sp by lia end);
         eapply KX; try eassumption;
         apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
    1: do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
         try (match goal with |- context [Z_to_bv 64 (?a + 352)] => replace (a + 352) with sp by lia end);
         try (match goal with |- context [Z_to_bv 64 (?a + 336)] => replace (a + 336) with sp by lia end);
         eapply KX; try eassumption;
         apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
    1: do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
         try (match goal with |- context [Z_to_bv 64 (?a + 352)] => replace (a + 352) with sp by lia end);
         try (match goal with |- context [Z_to_bv 64 (?a + 336)] => replace (a + 336) with sp by lia end);
         eapply KX; try eassumption;
         apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
    1: do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
         try (match goal with |- context [Z_to_bv 64 (?a + 352)] => replace (a + 352) with sp by lia end);
         try (match goal with |- context [Z_to_bv 64 (?a + 336)] => replace (a + 336) with sp by lia end);
         eapply KX; try eassumption;
         apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
    1: do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
         try (match goal with |- context [Z_to_bv 64 (?a + 352)] => replace (a + 352) with sp by lia end);
         try (match goal with |- context [Z_to_bv 64 (?a + 336)] => replace (a + 336) with sp by lia end);
         eapply KX; try eassumption;
         apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
  }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* each status's test, to + 0x11c: 42 (bltu taken ; li 666 ; beq not taken ; li 42 ; beq taken), the bitmask
     statuses (bltu not taken ; the mask bit ; beqz not taken), 666 (bltu taken ; li 666 ; beq taken) *)
  1: zstep; zstep; zstep; brF_t K5; clear K5; zstep; zstep; brF_f K6; clear K6; zstep; zstep; brF_t K5; clear K5.
  2-7: zstep; zstep; zstep; brF_f K5; clear K5; zstep; zstep; zstep; zstep; zstep; brF_f K6; clear K6.
  8: zstep; zstep; zstep; brF_t K5; clear K5; zstep; zstep; brF_t K6; clear K6.
  all: apply TAIL.
Qed.

End Walk.
