(*                          (                      ,                   /       ; C5 group A09, GETD; api r2         
   ASAN, pin         , lps         ): D17b/DUA/Tr2/Zd/ZdGetDictA1.v = the r2 port of         D17b/DUA/Zd/ZdGetDictA1.v
   (replay 0). Base:           's               then              (                   );                 no row; the
   four (AddrA.f_deflateGetDictionary + off) continuation pcs are the 11-15 text's own. r2 changes:
   (1) the posts keep rt_cellsA by            's placed A_dkitF.rt_cellsA_munch_lo (writes above
   [0, A_igdStmt.AGD_RT_HI)), since r2's A_hclearA.rt_cellsA_munch takes the A_rt_pages union;
   (2) for           's GETD band edition (ZdStmt2GDA.deflateGetDictionary_stmtA2, the lead's ruling): agdA_geo's
   dictLength bound `AddrA.img_hi <= lp` is `A_igdStmt.AGD_RT_HI <= lp` (both the image's top and dsl.c's statics band
   [d_fa_n, d_environ) lie above it), as 11-15 already had for dp;
   (3)      proof-only: the carved frame split into four fresh 8-byte pieces before the four saves (NEW helper Lemma
   frame4_freshA, Lib/Tac.rw_cells_split_CB), and a clear list on the frame's transport lia across the copy call.
   Symbol plus offset only. *)
(* reloc14 c2bb2cce3261a0aa21f3d4011b4b07c5 *)
(*              (ASan deflate, deflateGetDictionary's whole call, part 1,           ): the walk of deflateGetDictionary
   on the set-16 dsl ASan image ([a1115], partd/dis/a_deflateGetDictionary.s) in the footprint form, on a legal stream
   with both out-pointers not NULL (ZdPendingA1's recipe; the __asan_memcpy call through A_uwbodyF.amcR, as pc-inflate's
   A_igdF): the 32-byte frame, deflateStateCheck inline, len := min(strstart + lookahead, w_size); when len > 0,
   __asan_memcpy(dictionary, window + strstart + lookahead - len, len); *dictLength := len after ASan's 4-byte check of
   its target; Z_OK. U: ZdDictRawU.
   r2 (       's        ask, for dsl_serialize's K_DEF call into the image's static ser_win): the dictionary dp only
   has to lie above the image's runtime-data pages (pc-inflate's A_igdStmt.AGD_RT_HI, the bound of
   A_hclearA.rt_cellsA_munch), not above the whole image; the posts keep rt_cellsA by that munch lemma. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF A_rkKitA A_igdF A_igdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdPendingA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdLiftKit3A.   (*         general lemmas, copies of A_updwinF's *)
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.

Definition A_DGD : Z := AddrA.f_deflateGetDictionary.   (** [a1115] *)

(** the dictionary's length: min(strstart + lookahead, w_size) *)
Definition gd_len (ss la ws : Z) : Z := Z.min (ss + la) ws.

(** where things lie: the 32-byte frame and __asan_memcpy's 4096-byte window below it on the thread stack in HighMem;
    the z_stream pv, the state S and dictLength's u32 lp (application memory) apart from them and from each other *)
Definition agdA_geo (sp lo pv S lp : Z) : Prop :=
  lo + 32 + 4096 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 32 - 4096
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ AddrA.img_hi <= S /\ AddrA.img_hi <= pv /\ AddrA.img_hi <= lo
  /\ A_igdStmt.AGD_RT_HI <= lp /\ lp mod 4 = 0 /\ amem_rng lp 4 /\ (lp + 4 <= lo \/ sp <= lp)
  /\ (lp + 4 <= pv \/ pv + 112 <= lp) /\ (lp + 4 <= S \/ S + 5968 <= lp).

(** the footprint: the image, the frame with the copy's window, the z_stream, the state, dictLength, with their shadow *)
Definition agdA_fp (RNG : footprint) (sp pv S lp : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 32 - 4096) (32 + 4096) /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746 /\ rng RNG lp 4 /\ rng RNG (shadow_of lp) 1.

(** the copy, when len > 0: the source slice Sr's bytes, the destination dp's cells, where they lie, their shadow facts *)
Definition agdA_copy (RNG : footprint) (m : mem) (sp lp dp Sr n : Z) (src jd : list byte) : Prop :=
  bytes_at psegs m Sr src /\ length src = Z.to_nat n /\ rw_cells psegs m dp [CB (Z.to_nat n) jd]
  /\ AddrA.img_hi <= Sr /\ amem_rng Sr n /\ A_igdStmt.AGD_RT_HI <= dp /\ amem_rng dp n
  /\ (dp + n <= Sr \/ Sr + n <= dp) /\ (dp + n <= sp - 32 - 4096 \/ sp <= dp) /\ (Sr + n <= sp - 32 - 4096 \/ sp <= Sr)
  /\ (dp + n <= lp \/ lp + 4 <= dp)
  /\ shz psegs m Sr n /\ shz psegs m dp n /\ asan_win m Sr n /\ asan_win m dp n
  /\ rng RNG Sr n /\ rng RNG dp n /\ win_shad_rng RNG Sr n /\ win_shad_rng RNG dp n.

(**         (zlib 1.4): with ZdLiftKit3A (which loads ZdEnvA's stepper settings) the walk meets `Z.land v (2^k - 1)`
    where it met `v mod 2^k` with A_updwinF's *)
Lemma land64_modA : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land32_modA : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section Walk.
Context {rc : runConstT}.

(** r2 (    ): the carved 32-byte frame as four FRESH 8-byte pieces (Lib/Tac.rw_cells_split_CB), so that each of the four
    saves replaces a whole piece instead of re-splitting one CB 32 with growing firstn / skipn terms (2.3 -> 2.9 s user
    per save before) *)
Lemma frame4_freshA : forall (m : mem) A junk, rw_cells psegs m A [CB 32 junk] ->
  exists j0 j1 j2 j3, rw_cells psegs m A [CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3].
Proof.
  intros m A junk H.
  pose proof (rw_cells_split_CB psegs m A [] 32 junk [] [8; 8; 8; 8]%nat H eq_refl) as H'.
  cbn [app mk_CB_cells] in H'.
  do 4 eexists. exact H'.
Qed.

Lemma agd_walkA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S lp dp W : Z)
    (Q : machine_state -> Prop) (m : mem) (za zf st ws ss la : Z) (src jd : list byte) (jl : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  agdA_geo sp lo pv S lp -> agdA_fp RNG sp pv S lp -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
  stk_shz0 psegs m (sp - 32) 4096 ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  rw_cells psegs m (S + 80) [C4 (Z_to_bv 64 ws)] -> rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 W)] ->
  rw_cells psegs m (S + 172) [C4 (Z_to_bv 64 ss)] -> rw_cells psegs m (S + 180) [C4 (Z_to_bv 64 la)] ->
  rw_cells psegs m lp [C4 jl] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 -> shz psegs m lp 4 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st ->
  0 <= ss -> 0 <= la -> ss + la < 2 ^ 31 -> 0 < ws < 2 ^ 31 -> A_igdStmt.AGD_RT_HI <= dp < 2 ^ 64 -> 0 <= W < 2 ^ 64 ->
  (0 < gd_len ss la ws -> agdA_copy RNG m sp lp dp (W + (ss + la) - gd_len ss la ws) (gd_len ss la ws) src jd) ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     munch [(sp - 32 - 4096, sp); (shadow_of (sp - 32 - 4096), shadow_of (sp - 32 - 4096) + 512);
            (dp, dp + gd_len ss la ws); (lp, lp + 4)] m m' ->
     wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 32) 4096 ->
     (0 < gd_len ss la ws -> rw_cells psegs m' dp [CB (Z.to_nat (gd_len ss la ws)) src]) ->
     rw_cells psegs m' lp [C4 (Z_to_bv 64 (gd_len ss la ws))] ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DGD) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S lp dp W Q m za zf st ws ss la src jd jl x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20
    x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT SZ0 ZS SC C80 C96 C172 C180 CLP SZP SZS ZLP ZA ZF SOK
    SS0 LA0 SLR WSR DP0 W0 CPY K.
  unfold A_igdStmt.AGD_RT_HI in DP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI
                   & LPI & LP4 & LPM & LPK & LPV & LPS).
  unfold A_igdStmt.AGD_RT_HI in LPI.
  hide PVA. hide SA. hide PS. hide LPK. hide LPV. hide LPS.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RLP & RLPS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DGD in *.
  set (len := gd_len ss la ws) in *.
  assert (ELEN : id (len = Z.min (ss + la) ws)) by reflexivity. clearbody len.
  assert (LENR : 0 <= len < 2 ^ 31) by (unfold id in ELEN; lia).
  destruct (ZdPendingA1.shz4_byteA m lp LP4 ltac:(clear - LPI; lia) ZLP) as (r1 & R1 & ULP). hide R1. clear ZLP.
  (* the copy's stack window and its 512-byte shadow atom *)
  destruct (A_rkKitA.shStkF 32 sp ltac:(lia) ltac:(lia) SP16 ltac:(unfold HIGHMEM_LO in SPL; lia) SPH)
    as (NSTK & ESTK & SKB1 & SKB2).
  assert (N512 : nshz (sp - 32 - 4096) 4096 = 512%nat) by lia.
  unfold stk_shz0, shz0 in SZ0. rewrite N512 in SZ0.
  set (SSTK := shadow_of (sp - 32 - 4096)) in *.
  assert (ESSTK : id (SSTK = shadow_of (sp - 32 - 4096))) by reflexivity. clearbody SSTK.
  pose proof (A_rkKitA.sh_apart_stkF 32 pv 112 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(unhide PVA; clear - PVA LO; lia)) as SHPK.
  pose proof (A_rkKitA.sh_apart_stkF 32 S 5968 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(unhide SA; clear - SA LO; lia)) as SHSK.
  pose proof (A_rkKitA.sh_apart_stkF 32 lp 4 sp ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(unhide LPK; clear - LPK LO; lia)) as SHLK.
  rewrite (nshz_al pv 112) in SHPK by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SHSK by (Z.div_mod_to_equations; lia).
  assert (NL1 : Z.of_nat (nshz lp 4) = 1).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - LP4 LPI. Z.div_mod_to_equations. lia. }
  rewrite NL1 in SHLK.
  change (Z.of_nat (Z.to_nat (112 / 8))) with 14 in SHPK. change (Z.of_nat (Z.to_nat (5968 / 8))) with 746 in SHSK.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, LPM.
  hide PVM. hide SM. hide LPM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, ULP, RLPS, SHPK, SHSK, SHLK.
  unfold SHB in SZP, SZS, RPVS, RSS, SHV, ULP, RLPS, SHPK, SHSK, SHLK.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (LPR : 0 < lp /\ lp + 4 <= 2 ^ 47) by (unhide LPM; clear - LPI LPM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SLS : 2147450880 <= Z.shiftr lp 3 + 2147450880 /\ Z.shiftr lp 3 + 2147450880 + 1 <= 17592186044416 + 2147450880)
    by (clear - LPR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN512 : Z.of_nat (length (repeat (Z_to_bv 8 0) 512)) = 512) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVL := Z.shiftr lp 3 + 2147450880) in *.
  assert (ESVL : id (SVL = Z.shiftr lp 3 + 2147450880)) by reflexivity. clearbody SVL.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
  (* dictLength apart from every shadow window (shadow band vs application memory) *)
  assert (DJ1 : lp + 4 <= SVP \/ SVP + 14 <= lp) by (unhide LPM; clear - LPM SPS; lia).
  assert (DJ2 : lp + 4 <= SVS \/ SVS + 746 <= lp) by (unhide LPM; clear - LPM SSS; lia).
  assert (DJ3 : lp + 4 <= SVL \/ SVL + 1 <= lp) by (unhide LPM; clear - LPM SLS; lia).
  assert (DJ4 : lp + 4 <= SSTK \/ SSTK + 512 <= lp) by (unhide LPM; clear - LPM SKB1 SKB2; lia).
  hide DJ1. hide DJ2. hide DJ3. hide DJ4. hide SHPK. hide SHSK. hide SHLK.
  assert (LLP : Z.land lp 7 = lp mod 8) by (apply ZdPendingA1.land7A; clear - LPR; lia).
  pose proof (munch_refl [(sp - 32 - 4096, sp); (SSTK, SSTK + 512); (dp, dp + len); (lp, lp + 4)] m) as MU.
  pose proof (munch_refl [(sp - 32, sp)] m) as MU0.
  pose proof (wmono_refl psegs m) as WM.
  (* addi sp,-32 ; sd ra / s0 / s1 / s2 (the frame stores: the sides of the stack in view) ; mv a4,a0 ; li a0,-2 ;
     beqz a4 *)
  zstep. carve_frame 32%nat ST. unhide PVA. unhide SA. unhide LPK.
  destruct (frame4_freshA _ _ _ FR) as (fj0 & fj1 & fj2 & fj3 & FR'). clear FR. rename FR' into FR.                  
  (* r2 (    ): the four saves carry no cell fact of the stream / state / dictLength / GOT; each is re-carried once
     after them across the frame's munch MU0 / WM (zstep re-proved all of them at each save: 2.1-2.2 s user each) *)
  hide ZS. hide SC. hide C80. hide C96. hide C172. hide C180. hide CLP. hide GOT. hide SHV.
  zstep. zstep. zstep. zstep.
  unhide ZS. eapply rw_cells_transport in ZS; [| exact MU0 | exact WM | cbn [disjoint_from cells_size csize Nat.add];
    repeat split; try exact I; lia].
  unhide SC. eapply rw_cells_transport in SC; [| exact MU0 | exact WM | cbn [disjoint_from cells_size csize Nat.add];
    repeat split; try exact I; lia].
  unhide C80. eapply rw_cells_transport in C80; [| exact MU0 | exact WM | cbn [disjoint_from cells_size csize Nat.add];
    repeat split; try exact I; lia].
  unhide C96. eapply rw_cells_transport in C96; [| exact MU0 | exact WM | cbn [disjoint_from cells_size csize Nat.add];
    repeat split; try exact I; lia].
  unhide C172. eapply rw_cells_transport in C172; [| exact MU0 | exact WM | cbn [disjoint_from cells_size csize Nat.add];
    repeat split; try exact I; lia].
  unhide C180. eapply rw_cells_transport in C180; [| exact MU0 | exact WM | cbn [disjoint_from cells_size csize Nat.add];
    repeat split; try exact I; lia].
  unhide CLP. eapply rw_cells_transport in CLP; [| exact MU0 | exact WM | cbn [disjoint_from cells_size csize Nat.add];
    repeat split; try exact I; lia].
  unhide GOT. eapply rw_cells_transport in GOT; [| exact MU0 | exact WM | cbn [disjoint_from cells_size csize Nat.add];
    repeat split; try exact I; lia].
  unhide SHV. eapply rw_cells_transport in SHV; [| exact MU0 | exact WM | cbn [disjoint_from cells_size csize Nat.add];
    repeat split; try exact I; lia].
  hide PVA. hide SA. hide LPK.
  zstep. zstep. zstep. brF_f K0. clear K0.
  (* auipc ; ld GOT ; ld s0 = SHB ; add a3,a4,64 ; srl ; add ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* zfree *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* add a3,a4,56 ; srl a6 ; add a6 ; lbu shadow(pv + 56) ; bnez ; ld state ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* srl a7,a5,3 ; add ; lbu shadow(S) ; bnez ; ld state->strm ; beq a7,a4 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
  (* add a5,a5,8 ; srl ; add ; lb shadow(S + 8) ; bnez ; lw status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by lia.
  (* + 0xe8, after the status test *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a7' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 2147450880) x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp)
                 (Z_to_bv 64 lp) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) a5' (Z_to_bv 64 (SVP + 7)) a7'
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrA.f_deflateGetDictionary + 0xe8)) fc None M0 (seg_rom psegs)))
  end.
  { intros a5' a7'.
    (* lbu shadow(pv + 56) ; bnez ; ld a3 = state *)
    sh_rd SZP 7. zstep. zstep. if_false. zstep.
    (* add a0,a3,172 ; srl a4 ; add a4 ; lb shadow(S + 172) ; bnez *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity). zstep. if_false.
    (* add a0,a3,180 ; srl a4 ; add a4 ; lb a5 = shadow(S + 180) ; lwu a4 = strstart ; bnez a5 *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 180) 22. sh_rd SZS 22. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. rewrite ?(ZdLiftKit3A.zx32_lit ss) by lia. zstep. if_false.
    (* add a0,a3,80 ; srl a5 ; add a5 ; lb a6 = shadow(S + 80) ; lwu a5 = lookahead ; bnez a6 *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 80) 10. sh_rd SZS 10. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. rewrite ?(ZdLiftKit3A.zx32_lit la) by lia. zstep. if_false.
    (* lw a0 = w_size ; addw s1,a5,a4 *)
    zstep. rewrite (sx32_small ws) by lia. zstep. rewrite (ZdLiftKit3A.swrap32_small (la + ss)) by lia.
    (* + 0x190: the dictLength store and the return, at any memory the walk reaches (the copy or not) *)
    assert (TAIL3 : forall (M : mem) (ra' s2' t0' t1' t2' a0' a1' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      munch [(sp - 32 - 4096, sp); (SSTK, SSTK + 512); (dp, dp + len); (lp, lp + 4)] m M -> wmono psegs m M ->
      mem_inv psegs M -> stk psegs M lo (sp + -32) -> u8ro psegs M SSTK (repeat (Z_to_bv 8 0) 512) ->
      rw_cells psegs M (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs M lp [C4 jl] ->
      u8ro psegs M SVL [Z_to_bv 8 r1] ->
      (0 < len -> rw_cells psegs M dp [CB (Z.to_nat len) src]) ->
      evtF psegs RNG Q
        (MS (mkR ra' (Z_to_bv 64 (sp + -32)) x3 x4 t0' t1' t2' (Z_to_bv 64 2147450880) (Z_to_bv 64 len) a0' a1'
                 (Z_to_bv 64 lp) a3' a4' a5' a6' a7' s2' x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6')
            F (Z_to_bv 64 (AddrA.f_deflateGetDictionary + 0x190)) fc None M (seg_rom psegs))).
    { intros M u1 u18 u5 u6 u7 u10 u11 u13 u14 u15 u16 u17 u28 u29 u30 u31 MUM WMM MIM STM SZM FRM CLM ULM DCM.
      try clear ZS. try clear SC. try clear C80. try clear C96. try clear C172. try clear C180. try clear CLP.
      try clear FR. try clear ST. try clear MU. try clear MU0. try clear WM. try clear ULP. try clear SZ0.
      pose proof (munch_refl [(lp, lp + 4); (sp + -32, sp)] M) as MU2. pose proof (wmono_refl psegs M) as WM2.
      rename MUM into MU, WMM into WM.
      (* beqz a2 (lp <> 0) ; srl a0,a2,3 ; add a0,a0,s0 ; lb shadow(lp) ; bnez *)
      zstep. brF_f K9. clear K9.
      zstep. zstep. replace (Z.shiftr lp 3 + 2147450880) with (SVL + 0) by (unfold id in ESVL; rewrite ESVL; lia).
      pose proof (u8ro_read psegs _ _ _ 0 (Z_to_bv 8 r1) (wa (SVL + 0)) ULM eq_refl ltac:(lia) eq_refl) as RDLP.
      zstep. rewrite (A_flag.sxb_small r1) by (unhide R1; clear - R1; lia). zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M2 _) =>
        assert (TAIL4 : forall a1'' : word,
          evtF psegs RNG Q
            (MS (mkR u1 (Z_to_bv 64 (sp + -32)) x3 x4 u5 u6 u7 (Z_to_bv 64 2147450880) (Z_to_bv 64 len) (Z_to_bv 64 r1)
                     a1'' (Z_to_bv 64 lp) u13 u14 u15 u16 u17 u18 x19 x20 x21 x22 x23 x24 x25 x26 x27 u28 u29 u30 u31)
                F (Z_to_bv 64 (AddrA.f_deflateGetDictionary + 0x1a4)) fc None M2 (seg_rom psegs)))
      end.
      { intros a1''.
        (* li a0,0 ; sw s1 = len -> lp ; ld ra / s0 / s1 / s2 ; add sp,32 ; ret *)
        zstep. unhide LPK. unhide DJ1. unhide DJ2. unhide DJ3. unhide DJ4. zstep.
        hide LPK. hide DJ1. hide DJ2. hide DJ3. hide DJ4.
        zstep. zstep. zstep. zstep. zstep. release_frame FRM STM sp.
        zstep.
        apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 32)] => replace (a + 32) with sp by lia end).
        eapply K.
        - exact MU.
        - exact WM.
        - assumption.
        - apply (A_dkitF.rt_cellsA_munch_lo _ m _ RT MU WM). intros xx Hxx. cbn [outside].
          unhide LPM. clear - Hxx LI LO SPL SKB1 DP0 LPI. repeat split; try exact I; lia.
        - exact STM.
        - apply (A_igdF.stk_shz0_u8ro _ (sp + -32) SSTK ltac:(lia) ltac:(lia) ltac:(unfold id in ESSTK; exact ESSTK)).
          first [ exact SZM
                | unfold u8ro in *; eapply bytes_at_transport; [exact SZM| exact MU2|];
                  rewrite repeat_length; cbn [disjoint_from]; unhide LPM; repeat split; try exact I; lia ].
        - intros LP. destruct (CPY LP) as (_ & _ & _ & _ & _ & _ & _ & _ & DSK & _ & DLP & _).
          eapply rw_cells_transport; [exact (DCM LP)| exact MU2| exact WM2|].
          cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia.
          repeat split; try exact I; lia.
        - exact CLM. }
      unhide R1. destruct R1 as [E1|(P8 & R1)].
      - subst r1. brF_f K10. clear K10. apply TAIL4.
      - brF_t K10. clear K10. zstep. zstep. zstep. rewrite LLP, P8, (ZdPendingA1.blt3A r1 R1). apply TAIL4. }
    (* + 0x148, s1 = len (bltu s1,a0 taken: len = la + ss; else mv s1,a0: len = w_size) *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (TAIL2 : forall a0' a6' a7'' : word,
        evtF psegs RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 2147450880) (Z_to_bv 64 len) a0'
                   (Z_to_bv 64 dp) (Z_to_bv 64 lp) (Z_to_bv 64 S) (Z_to_bv 64 ss) (Z_to_bv 64 la) a6' a7''
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrA.f_deflateGetDictionary + 0x148)) fc None M1 (seg_rom psegs)))
    end.
    { intros a0' a6' a7''.
      (* beqz a1 (dp <> 0) ; beqz s1 *)
      zstep. brF_f K8. clear K8. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KZ; zify_cond KZ end.
      - (* len = 0: straight to + 0x190 *)
        eapply TAIL3; try eassumption. intros LP. exfalso. lia.
      - (* len > 0: the copy *)
        assert (LP : 0 < len) by lia. clear KZ.
        destruct (CPY LP) as (SRC & LSRC & DST & SRI & SRM & DPI & DPM & DSR & DSK & SSK & DLP & SHs & SHd & AWs & AWd
                              & RGs & RGd & WSs & WSd).
        unfold A_igdStmt.AGD_RT_HI in DPI.
        (* mv s2,a2 ; add a0,a3,96 ; srl a2,a0,3 ; add a2,a2,s0 ; lbu a2 = shadow(S + 96) ; bnez ; ld a0 = window *)
        zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 96) 12. sh_rd SZS 12. zstep. zstep. if_false. zstep.
        (* add a4,a4,a5 ; sll a2,s1,32 ; add a0,a0,a4 ; srl a2,a2,32 ; sub a3,a0,a2 ; mv a0,a1 ; mv a1,a3 ; jal *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        unfold amem_rng, SHB, HIGHMEM_LO in SRM, DPM.
        (*         (1.4): ZdLiftKit3A loads ZdEnvA's stepper settings, which leave `Z.land v (2^k - 1)` where
           A_updwinF's left `v mod 2^k` *)
        rewrite ?land64_modA, ?land32_modA.
        rewrite (Z.mod_small (W + (ss + la)) 18446744073709551616) by lia.
        rewrite (Z.mod_small len 4294967296) by lia.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => rename mc into mc1 end.
        (* the copy's facts at the call: the frame stores were the only writes *)
        assert (SRC1 : bytes_at psegs mc1 (W + (ss + la) - len) src).
        { eapply bytes_at_transport; [exact SRC| exact MU0|]. rewrite LSRC, Z2Nat.id by lia. cbn [disjoint_from].
          repeat split; try exact I; lia. }
        assert (DST1 : rw_cells psegs mc1 dp [CB (Z.to_nat len) jd]).
        { eapply rw_cells_transport; [exact DST| exact MU0| exact WM|]. cbn [disjoint_from cells_size csize].
          rewrite Nat.add_0_r, Z2Nat.id by lia. repeat split; try exact I; lia. }
        pose proof (A_igdF.shadow_band (W + (ss + la) - len) len ltac:(lia) ltac:(lia) ltac:(lia)) as SBs.
        pose proof (A_igdF.shadow_band dp len ltac:(lia) ltac:(lia) ltac:(lia)) as SBd.
        assert (SHs1 : shz psegs mc1 (W + (ss + la) - len) len)
          by (eapply A_igdF.shz_transport; [lia| lia| exact SHs| exact MU0| cbn [disjoint_from]; repeat split; try exact I; lia]).
        assert (SHd1 : shz psegs mc1 dp len)
          by (eapply A_igdF.shz_transport; [lia| lia| exact SHd| exact MU0| cbn [disjoint_from]; repeat split; try exact I; lia]).
        assert (RT1 : rt_cellsA mc1).
        { apply (ZdLiftKit3A.rt_cellsA_eq_on m mc1 RT). intros xx Hxx. apply MU0. cbn [outside].
          clear - Hxx LI LO SPL. repeat split; try exact I; lia. }
        assert (SZc : stk_shz0 psegs mc1 (sp + -32) 4096).
        { apply (A_igdF.stk_shz0_u8ro mc1 (sp + -32) SSTK ltac:(lia) ltac:(lia) ltac:(unfold id in ESSTK; exact ESSTK)).
          first [ exact SZ0
                | unfold u8ro in *; eapply bytes_at_transport; [exact SZ0| exact MU0|];
                  rewrite repeat_length; cbn [disjoint_from]; repeat split; try exact I; lia ]. }
        pose proof (proj2 (stk_split psegs mc1 lo (sp + -32 - 4096) (sp + -32) ST ltac:(lia))) as STW.
        assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mc1 (sp + -32 - 4096) 4096)
          by (eapply A_dkitF.stk_mappedA; [exact STW| lia| lia| lia]).
        clear STW.
        assert (RSTKW : rng RNG (sp + -32 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
        eapply (A_uwbodyF.amcR AsanCalleeR6a.asan_memcpy_run6aR_ok RNG Q mc1 F fc) with (spc := sp + -32) (D := dp)
          (Sr := W + (ss + la) - len) (n := len) (src := src) (junk := jd);
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO;
          [ reflexivity | lia | lia | lia | lia | lia | lia | exact SRC1 | exact LSRC | exact DST1 | lia
          | intros _; refine (conj SHs1 (conj SHd1 (conj _ _))); eapply A_dkitF.asan_win_wmono; eassumption
          | exact RT1 | assumption | lia | lia | exact SZc | exact MAPW | lia | lia | exact RIMG | exact RSTKW
          | exact RGs | exact RGd | intros _; exact (conj WSs WSd) | ].
        intros v5 v6 v7 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 m2 DA1 MU1 WM1 SZ1 MI1.
        rewrite ret_pc_even by lia.
        (* carry the walk's facts across the call *)
        pose proof ESSTK as ES'. unfold id in ES'.
        rewrite NSTK, <- ES' in MU1.
        unfold stk_shz0, shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in SZ1. rewrite N512, <- ES' in SZ1.
        assert (FR1 : rw_cells psegs m2 (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1]).
        { eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add].
          (* r2 (    ): the frame apart from dp's window (DSK) and the stack's shadow atom (SKB2 / SPL); 2.7 s user over
             the whole context *)
          repeat split; try exact I; clear - DSK SKB2 SPL; lia. }
        assert (CLP1 : rw_cells psegs m2 lp [C4 jl]).
        { eapply rw_cells_transport; [exact CLP| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add].
          unhide LPK. unhide DJ4. repeat split; try exact I; lia. }
        assert (ULP1 : u8ro psegs m2 SVL [Z_to_bv 8 r1]).
        { unfold u8ro in *. eapply bytes_at_transport; [exact ULP| exact MU1|]. cbn [disjoint_from length].
          unhide SHLK. unfold shadow_of, SHB in ES'.
          (* r2 (    ): lp's shadow byte apart from dp (DPM / SLS), the stack (SPL) and its shadow atom (SHLK / ES');
             2.7 s user over the whole context *)
          repeat split; try exact I; clear - DPM SLS SPL SHLK ES'; lia. }
        assert (ST1 : stk psegs m2 lo (sp + -32)) by (eapply A_dkitF.stk_wmonoA; [exact ST| lia| exact WM1]).
        assert (MU' : munch [(sp - 32 - 4096, sp); (SSTK, SSTK + 512); (dp, dp + len); (lp, lp + 4)] m m2).
        { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU1]].
          unfold sub_fp. intros xx Hxx. cbn [outside] in *. destruct Hxx as (H1 & H2 & H3 & H4 & _).
          repeat split; try exact I; lia. }
        pose proof (wmono_trans psegs _ _ _ WM WM1) as WM'.
        (* mv a2,s2 *)
        zstep.
        eapply (TAIL3 m2); [exact MU'| exact WM'| exact MI1| exact ST1| exact SZ1| exact FR1| exact CLP1| exact ULP1
                           | intros _; exact DA1]. }
    zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KL; zify_cond KL end.
    - replace (la + ss) with len by (unfold id in ELEN; lia). apply TAIL2.
    - zstep. replace (Z_to_bv 64 ws) with (Z_to_bv 64 len) by (unfold id in ELEN; f_equal; lia). apply TAIL2. }
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - (* 42: bltu taken ; li 666 ; beq not taken ; li 42 ; bne not taken ; j *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_f K7. clear K7.
    zstep. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. apply TAIL.
  - (* 666 *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. apply TAIL.
Qed.

End Walk.
