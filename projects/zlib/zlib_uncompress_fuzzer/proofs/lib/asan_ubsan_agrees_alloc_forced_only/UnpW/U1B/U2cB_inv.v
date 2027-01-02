(* reloc-zl14c *)
(* [U14B] A2 2026-11-12: the 1.4 uncompress chain.  This text is a 3-way merge (tools/merge3.sh): the view's text
   (1.3.1 combined, moved), the 1.3.1 ASan twin as base, and G's 1.4 ASan twin U1A/U2cA_inv (a worker's cure C36)
   moved to the combined image by tools/g2b.py; conflicts resolved by hand (marked [U14B]). *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP Bytes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad STree AsanCtrl AsanEmbed AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg RtCells AProto ABase ABytes AMalloc_iface AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.U2A Require Import U2AShadow U2AArr U2cA_glue.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.U2A Require Import U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.U1B Require Import U2BObj U2BClient U2BIface U2BGlue U2BIfaceS InfBBase InfBIface U2cB_pre.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U2cB_inv () := KReplay.lz_vm "##wUI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4LibA5ExecF9footprintI!t:zSpec8AsanCtrl6astate00!un,4Init9Datatypes4list00I:!t\yUnpW5BothW5ABase6ablock00I45stdpp9bitvector;definitions2bv00K!wr=N02!sD=8positive!sKI3!v:<6option00C!v<~!v<%=AM!sE%iface5AHEAPC=!tD}3U1B8U2cB_inv7CANSEC12AI3Inv8uc_shapeC<!tO~!tO:7uc_keep!us~!us@>!us'_facts!y225Logic3and00C46Stdlib5Lists4List2InK!|X~!|X71!t?~!t?3kind!|c?1Z02C!vP8not!tv~!tv81!~[G1!xO82or!#613!s@&eq!#4G?Z!sx;ex!#9U|!#8A/4aptrC!w2~!w2/4ablkC5!{o&6ZArith6BinInt1Z3add!#69~!#696<aclient_addr!tK~!tK83aci!wA~!wA09in_rangesK!#=r@2!#>:<prod!{5/!sF81!uH~W3U1B6U2BObj8A_OUTBUF!uFB1!w$~!w$08ablk_lin!{G<2le!t[~!t[07AIMG_HI!#3Jy3Lib8RunConst4ATOP!~4=pow!sC<7div_mod!sd=mul!sC=div!sC<6modulo!sF<=mod_pos_boun!tO=2lt!siAneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!w}y6Common7RunDraw:atop!~t%!uZ<>pow!vE$nonneg!#:L74True00!sj<:pow!sf+!sJ&9micr!uy$:ZM!s1';!s_%!ug$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#>n>1Z!t_M2!#4m;3nat!sEC1!vBN2!sRN!s~76VarMap1t!uS8!sD,!sbA2I!sD?!xb75Tauto8GFormula08I!vyC7!sQ'!#HC+!su35eKind!#;1<uni!t\?4!#Da&!t|D7!sJF4K!uHL1!zU>5PExpr!sI8!st13Op2!z~/!us8!sF=!#RF&2!tZE!sIF3!sIE5!uHI5!w1F!sqJ3!yO<8B!sq&!sH6!|\-CZ!sT$Checker_soundK!#J@:1!zF=bool!#BQ>!sF$1!tZA=!tZ0!sR6!}6&4f!{y5!ts%5Fals!#80>6shiftrC!#ZD?;bv_unsigned!#A>~!#A>-3KLS!w>9or!vV89SatDivModCZ_mod!#:V%!s,&!zjE7!t<<2!z]F6!sJF3!#S978eq_ind_r!{GD!#9o%5!sOK7!xd<?!xd%_div_pow!~KF4!#CR<sub!vY83and!#I;~!#I;1in_block!#Hw~!#Hw/in_fake!#UC~9AsanEmbed4sha!#46:x!w+~!w+27ab!#Sw~!#Sw,!t>,siz!w'~!w'/6ASHOFF!}]86eq_sym!#Vh~!#Vh6;shad_unshad!#TN~3U1B7U2BGlue5shadE!u`~!u`8BAI!}w%s_disjoint!wO<indI!#bD~!#bD50!}38!#MW$1!tw89False_ind!#Tz}9LiaTuning9zify_doneC!#?[:3fst!sC=sn!#=s~!#=s/?ablk_clear_band".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Section AI.
Variable AI : AMallocIface.
Notation CI := (aci AI).
Notation FB1 F := (mkABlock (ABFake 0) F 64).   (* [comment removed for export] *)
Notation FB2 F := (mkABlock (ABFake 2) F 256).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma client_outside_blk : forall L RNG st LB LB0 m b SP a,
  AHEAP AI L RNG st LB m -> In b LB -> ~ In b LB0 -> (forall b', In b' LB0 -> In b' LB) ->
  ablk (ab_addr b) (ab_addr b + ab_size b) -> ATOP <= SP ->
  aclient_addr CI LB0 SP a -> ~ (ab_addr b <= a < ab_addr b + ab_size b).
Proof.
  intros L RNG st LB LB0 m b SP a AH HB NB SUB BK LOSP Ha.
  pose proof (ablk_lin _ _ BK) as (K1 & K2 & K3 & K4). unfold AIMG_HI in K1.
  assert (BB : forall b', In b' LB0 -> AIMG_HI <= ab_addr b' /\ 0 <= ab_size b' /\ ab_addr b' + ab_size b' <= ATOP).
  { intros b' Hb'. apply (AI_block_bounds AI _ _ _ _ _ b' AH). apply SUB. exact Hb'. }
  atop_facts.
  destruct Ha as [HSP|[(iv & Hiv & Hr)|[(b' & Hb' & Hr)|(a' & Ha' & ->)]]].
  - lia.
  - pose proof (AI_aci_img AI iv Hiv) as X. unfold AIMG_HI in *. lia.
  - assert (NE : b <> b') by (intros ->; exact (NB Hb')).
    pose proof (AI_blocks_disjoint AI _ _ _ _ _ b b' AH HB (SUB _ Hb') NE) as D. lia.
  - assert (A47 : 0 <= a' < 2^47).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); pose proof (AI_aci_lo AI iv Hiv); unfold AIMG_HI in *; lia
        | pose proof (BB _ Hb') as BX; cbn [ab_addr ab_size] in BX; unfold AIMG_HI in *; lia]. }
    pose proof (shad_in_band a' A47) as SB. apply (ablk_clear_band _ _ (shad a') BK). lia.
Qed.

(* [comment removed for export] *)
Lemma client_outside_fsh : forall L RNG st LB LB0 m c F N SP a,
  AHEAP AI L RNG st LB m -> In (mkABlock (ABFake c) F N) LB -> ~ In (mkABlock (ABFake c) F N) LB0 -> (forall b', In b' LB0 -> In b' LB) ->
  (forall b', In b' LB0 -> ablk (ab_addr b') (ab_addr b' + ab_size b')) ->
  ablk F (F + N) -> F mod 8 = 0 -> N mod 8 = 0 -> 0 <= N -> ATOP <= SP ->
  aclient_addr CI LB0 SP a -> ~ (Z.shiftr F 3 + 2147450880 <= a < Z.shiftr F 3 + 2147450880 + N / 8).
Proof.
  intros L RNG st LB LB0 m c F N SP a AH HB NB SUB LBH BK F8 N8 N0 LOSP Ha.
  pose proof (ablk_lin _ _ BK) as (K1 & K2 & K3 & K4). unfold AIMG_HI in K1.
  assert (BB : forall b', In b' LB0 -> AIMG_HI <= ab_addr b' /\ 0 <= ab_size b' /\ ab_addr b' + ab_size b' <= ATOP).
  { intros b' Hb'. apply (AI_block_bounds AI _ _ _ _ _ b' AH). apply SUB. exact Hb'. }
  atop_facts.
  assert (SHB : KLS <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + N / 8 <= 0x10007fff8000).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold KLS. Z.div_mod_to_equations. lia. }
  destruct Ha as [HSP|[(iv & Hiv & Hr)|[(b' & Hb' & Hr)|(a' & Ha' & ->)]]].
  - lia.
  - pose proof (AI_aci_img AI iv Hiv) as X. unfold AIMG_HI, KLS in *. lia.
  - intros X. eapply (ablk_clear_band _ _ a (LBH _ Hb')); [unfold KLS in *; lia| exact Hr].
  - assert (A47 : 0 <= a' < 2^47).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c' & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); pose proof (AI_aci_lo AI iv Hiv); unfold AIMG_HI in *; lia
        | pose proof (BB _ Hb') as BX; cbn [ab_addr ab_size] in BX; unfold AIMG_HI in *; lia]. }
    assert (OUTF : ~ (F <= a' < F + N)).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c' & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); unfold AIMG_HI in *; lia|].
      assert (NE : mkABlock (ABFake c) F N <> mkABlock (ABFake c') FA fn) by (intros E; apply NB; rewrite E; exact Hb').
      pose proof (AI_blocks_disjoint AI _ _ _ _ _ _ _ AH HB (SUB _ Hb') NE) as D. cbn [ab_addr ab_size] in D. lia. }
    rewrite shad_div in *. unfold ASHOFF in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    clear - A47 OUTF F8 N8 N0 K1 K2. Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
Lemma client_outside_flag : forall L RNG st LB LB0 m FLG SP a,
  AHEAP AI L RNG st LB m -> (forall b', In b' LB0 -> In b' LB) ->
  ablk FLG (FLG + 1) -> (forall b, In b LB -> FLG + 1 <= ab_addr b \/ ab_addr b + ab_size b <= FLG) -> ~ in_ranges CI FLG ->
  ATOP <= SP ->
  aclient_addr CI LB0 SP a -> a <> FLG.
Proof.
  intros L RNG st LB LB0 m FLG SP a AH SUB GB GBL GCI LOSP Ha.
  pose proof (ablk_lin _ _ GB) as (K1 & K2 & K3 & K4). unfold AIMG_HI in K1.
  assert (BB : forall b', In b' LB0 -> AIMG_HI <= ab_addr b' /\ 0 <= ab_size b' /\ ab_addr b' + ab_size b' <= ATOP).
  { intros b' Hb'. apply (AI_block_bounds AI _ _ _ _ _ b' AH). apply SUB. exact Hb'. }
  atop_facts.
  destruct Ha as [HSP|[(iv & Hiv & Hr)|[(b' & Hb' & Hr)|(a' & Ha' & ->)]]].
  - lia.
  - intros ->. apply GCI. exists iv. split; [exact Hiv| exact Hr].
  - pose proof (GBL b' (SUB _ Hb')). lia.
  - assert (A47 : 0 <= a' < 2^47).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c' & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); pose proof (AI_aci_lo AI iv Hiv); unfold AIMG_HI in *; lia
        | pose proof (BB _ Hb') as BX; cbn [ab_addr ab_size] in BX; unfold AIMG_HI in *; lia]. }
    pose proof (shad_in_band a' A47) as SB. intros X. apply (ablk_clear_band _ _ (shad a') GB); lia.
Qed.

(* [comment removed for export] *)
Lemma aclient_addr_weaken : forall LB LB0 SP SP0 a,
  (forall b, In b LB0 -> In b LB) -> SP <= SP0 -> aclient_addr CI LB0 SP0 a -> aclient_addr CI LB SP a.
Proof.
  intros LB LB0 SP SP0 a SUB LE [H|[H|[(b & Hb & Hr)|(a' & [H|[H|(c & FA & fn & Hb & Hr)]] & ->)]]].
  - left. lia.
  - right. left. exact H.
  - right. right. left. exists b. split; [apply SUB; exact Hb| exact Hr].
  - right. right. right. exists a'. split; [left; exact H| reflexivity].
  - right. right. right. exists a'. split; [right; left; exact H| reflexivity].
  - right. right. right. exists a'. split; [right; right; exists c, FA, fn; split; [apply SUB; exact Hb| exact Hr]| reflexivity].
Qed.

(* [comment removed for export] *)
Lemma u2_img_of_aheap : forall L RNG st LB m, AHEAP AI L RNG st LB m -> u2_img m.
Proof.
  intros L RNG st LB m AH. pose proof (AI_relro AI L RNG st LB m AH) as R. unfold u2_img, AGOT_SUAR, AGOT_ZCALLOC, ASUAR, A_ZCALLOC, A_ZCFREE.
  split.
  - eapply rw_cells_recast; [apply (rw_cells_image0 bsegs m 0xd13f8 (le8 (Z_to_bv 64 891776)));
      [ intros a Ha; rewrite <- (Z_to_bv_bv_unsigned a); apply R; rewrite length_le8 in Ha; unfold ARELRO_LO, ARELRO_HI; lia
      | vm_compute; reflexivity | lia | rewrite length_le8; lia ]
      | cbn; split; exact I | reflexivity | reflexivity].
  - (* [U14B] A2: 1.4: the second conjunct of u2_img is True (no image word holds zcalloc / zcfree; U2BIface, c2) *) exact I.
Qed.

Lemma shadow_bytes_magree : forall P m m' s1 s2 f,
  magree bsegs P m m' -> shadow_bytes m s1 s2 f -> (forall a, s1 <= a < s2 -> P a) -> shadow_bytes m' s1 s2 f.
Proof.
  intros P m m' s1 s2 f HP SB HR. pose proof SB as (A & B & _). eapply shadow_bytes_agree; [exact SB|].
  intros s Hs. destruct (HP s ltac:(lia) (HR s Hs)) as [E _]. exact E.
Qed.

(* (1.4): a chain whose frame is not above prev stops at once, in every memory. *)
Lemma uchain_low : forall m m' top pc prev frame k tr,
  uchain m top pc prev frame k tr -> frame <= prev -> uchain m' top pc prev frame k tr.
Proof.
  intros m m' top pc prev frame k tr H LE. inversion H; subst; [apply uc_stop; assumption| lia| lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Keep.
Variables (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (L : alayout) (SPA Fu F1 FLG : Z).
Notation SP := (bv_unsigned sp).
Variable SL : Z.   (* [comment removed for export] *)
Hypothesis ESL : SL = SP + 8.
Notation DL := (SP + 16).   (* 1.4: &got in the 48-byte uncompress frame *)
Notation Zs := (Fu + 32).
Notation SHF := (Z.shiftr Fu 3 + 2147450880).

Definition uc_keep (a : Z) : Prop :=
     SPA <= a < 2^47
  \/ Fu <= a < Fu + 32 \/ Fu + 144 <= a < Fu + 256
  \/ SHF <= a < SHF + 32
  \/ DL <= a < DL + 8 \/ SL <= a < SL + 8
  \/ a = Z.shiftr DL 3 + 2147450880 \/ a = Z.shiftr SL 3 + 2147450880.

(* [comment removed for export] *)
Definition uc_frame (j8 j16 : list byte) (n0 : Z) (trc : list Z) (m : amem) : Prop :=
     (* [U14B] A2: the combined 1.4 UFRA names destLen (through sp) and sourceLen (slot 16 holds its shadow address) *)
     rw_cells bsegs m SPA (UFRA sp SL Fu j8 j16)
  /\ rw_cells bsegs m (SP + -104) (UFRB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
  /\ stk bsegs m (SPA + 56) (SP + -104)
  /\ rw_cells bsegs m Fu UFHD /\ rw_cells bsegs m (Fu + 248) [C8 (Z_to_bv 64 FLG)]
  /\ rw_cells bsegs m SHF UFSH
  /\ rw_cells bsegs m DL [C8 (Z_to_bv 64 262144)] /\ rw_cells bsegs m SL [C8 (Z_to_bv 64 n0)]
  /\ shadow_bytes m (Z.shiftr DL 3 + 2147450880) (Z.shiftr DL 3 + 2147450880 + 1) (fun _ => 0)
  /\ shadow_bytes m (Z.shiftr SL 3 + 2147450880) (Z.shiftr SL 3 + 2147450880 + 1) (fun _ => 0)
  /\ (forall k, (2 <= k)%nat -> uchain m (al_top L) AMALLOC_PC SP (bv_unsigned s0) k trc).

Hypothesis SPAB : SP - 176 <= SPA <= SP - 160.
Hypothesis SPT : SP <= 2^47.
Hypothesis TOP : al_top L <= 2^47.
Hypothesis S0SP : bv_unsigned s0 <= SP.   (* 1.4: uncompress hands its s0 = destLen (a fake-frame address) through *)

Lemma uc_frame_agree : forall j8 j16 n0 trc m m',
  magree bsegs uc_keep m m' -> uc_frame j8 j16 n0 trc m -> uc_frame j8 j16 n0 trc m'.
Proof using SPAB SPT TOP S0SP.
  intros j8 j16 n0 trc m m' AG (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11). unfold uc_frame.
  split; [eapply rw_cells_magree; [exact AG| exact A1|]; unfold UFRA; cbn [cells_size csize Nat.add]; intros a Ha; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A2|]; unfold UFRB; cbn [cells_size csize Nat.add]; intros a Ha; left; lia|].
  split; [eapply stk_magree; [exact AG| exact A3|]; intros a Ha; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A4|]; unfold UFHD; cbn [cells_size csize Nat.add]; intros a Ha; right; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A5|]; cbn [cells_size csize Nat.add]; intros a Ha; right; right; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A6|]; unfold UFSH; cbn [cells_size csize Nat.add]; intros a Ha; right; right; right; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A7|]; cbn [cells_size csize Nat.add]; intros a Ha; do 4 right; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A8|]; cbn [cells_size csize Nat.add]; intros a Ha; do 5 right; left; lia|].
  split; [eapply shadow_bytes_magree; [exact AG| exact A9|]; intros a Ha; do 6 right; left; lia|].
  split; [eapply shadow_bytes_magree; [exact AG| exact A10|]; intros a Ha; do 7 right; lia|].
  intros k Hk. eapply uchain_low; [exact (A11 k Hk)| exact S0SP].
Qed.
End Keep.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Inv.
Variables (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (L : alayout) (SPA Fu F1 FLG lo : Z).
Variables (S D n : Z) (payload : list Z) (ps : AsanCtrl.aptr) (LB0 : list ablock).
Variables (j8 j16 : list byte) (n0 : Z) (trc : list Z) (m0 : amem) (RNG0 : footprint) (sR : APS).
Notation SP := (bv_unsigned sp).
Variable SL : Z.   (* [comment removed for export] *)
Hypothesis ESL : SL = SP + 8.
Notation DL := (SP + 16).   (* 1.4: &got in the 48-byte uncompress frame *)
Notation Zs := (Fu + 32).
Notation SHF := (Z.shiftr Fu 3 + 2147450880).
Notation OB := A_OUTBUF.

(* [comment removed for export] *)
Definition LBn : list ablock := HB ps S 7176 :: FB2 Fu :: LB0.
(* [comment removed for export] *)
Definition ucx (Wd : Z) (st : ist) : ictx :=
  icx_of S D n OB 262144 Wd (t_cin st) (t_cout st) (8 * (n - t_cin st) + t_bits st + (262144 - t_cout st)).
Definition umu (st : ist) : Z := (8 * (n - t_cin st) + t_bits st + (262144 - t_cout st)) * 134217728 + (n - t_cin st).

(* [comment removed for export] *)
Definition uc_WRf : list (Z * Z) := [(OB, OB + 262144); (DL, DL + 8); (SL, SL + 8); (0, 32768)].
Definition uc_PF (a : Z) : Prop := aclient_addr CI LB0 SP a /\ ~ in_ranges uc_WRf a.

(* [comment removed for export] *)
Record uvw := UVW { v_lf : Z -> Z; v_cf : Z -> Z; v_wf : Z -> Z; v_fo : Z -> Z;
  v_zti : word; v_zto : word; v_zmsg : word; v_zopq : word; v_zdt : word; v_zadl : word; v_zres : word; v_zp1 : word; v_zp2 : word; v_zp3 : word;
  v_havedict : word; v_dmax : word; v_check : word; v_total : word; v_back : word; v_was : word; v_pad : word }.

Definition uc_emem (Wd : Z) (st : ist) (v : uvw) (m : amem) : Prop :=
  inf_emem (ucx Wd st) Zs st (v_lf v) (v_cf v) (v_wf v) (v_fo v) payload (v_zti v) (v_zto v) (v_zmsg v) (v_zopq v) (v_zdt v) (v_zadl v) (v_zres v)
           (v_zp1 v) (v_zp2 v) (v_zp3 v) (v_havedict v) (v_dmax v) (v_check v) (v_total v) (v_back v) (v_was v) (v_pad v) m.

Definition uc_shape (Wd : Z) (LB : list ablock) : Prop :=
  (Wd = 0 /\ LB = LBn) \/ (exists pw, LB = HB pw Wd 32768 :: LBn /\ Wd mod 16 = 0 /\ ablk Wd (Wd + 32768)).

Definition uc_inv (Wd : Z) (RNG : footprint) (s : APS) (LB : list ablock) (st : ist) (v : uvw) (m : amem) : Prop :=
     AHEAP AI L RNG (aps_m s) LB m
  /\ inf_objs AI RNG LB (ucx Wd st) Fu Zs payload m
  /\ ainv (ucx Wd st) st (v_lf v) (v_cf v) /\ t_mode st <> MEM
  /\ uc_emem Wd st v m
  /\ stk bsegs m lo SPA /\ mem_inv bsegs m
  /\ uc_frame ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL j8 j16 n0 trc m
  /\ magree bsegs uc_PF m0 m
  /\ aps_ok L s /\ aps_rest s = aps_rest sR /\ fp_le RNG0 RNG
  /\ uc_shape Wd LB.

Hypothesis LOC : ATOP + 4096 <= lo.
Hypothesis LOSPA : lo <= SPA.
Hypothesis SPAB : SP - 176 <= SPA <= SP - 160.
Hypothesis SPT : SP + 48 <= 2^47.   (* [comment removed for export] *)
Hypothesis FU256 : Fu mod 256 = 0.
Hypothesis FUB : ablk Fu (Fu + 256).
Hypothesis F1128 : F1 mod 64 = 0.
Hypothesis F1B : ablk F1 (F1 + 64).
Hypothesis F1IN : In (FB1 F1) LB0.
Hypothesis LBH : forall b, In b LB0 -> ablk (ab_addr b) (ab_addr b + ab_size b).
Hypothesis SBK : ablk S (S + 7176).
Hypothesis OBC : exists iv, In iv CI /\ fst iv <= OB /\ OB + 262144 <= snd iv.

Lemma uc_shape_facts : forall Wd RNG st LB m,
  AHEAP AI L RNG st LB m -> uc_shape Wd LB ->
     (forall b, In b LB0 -> In b LB)
  /\ In (FB2 Fu) LB /\ ~ In (FB2 Fu) LB0 /\ In (HB ps S 7176) LB /\ ~ In (HB ps S 7176) LB0
  /\ (Wd = 0 \/ exists pw, In (HB pw Wd 32768) LB /\ ~ In (HB pw Wd 32768) LB0 /\ ablk Wd (Wd + 32768)
                           /\ HB pw Wd 32768 <> FB2 Fu /\ HB pw Wd 32768 <> FB1 F1).
Proof.
  intros Wd RNG st LB m AH SH. pose proof (AI_blocks_nodup AI _ _ _ _ _ AH) as ND.
  destruct SH as [(-> & ->)|(pw & -> & W16 & WB)]; unfold LBn in *.
  - inversion ND as [|x1 l1 N1 ND1]; subst. inversion ND1 as [|x2 l2 N2 ND2]; subst.
    split; [intros b Hb; right; right; exact Hb|].
    split; [right; left; reflexivity|]. split; [exact N2|]. split; [left; reflexivity|].
    split; [intros X; apply N1; right; exact X|]. left. reflexivity.
  - inversion ND as [|x0 l0 N0 ND0]; subst. inversion ND0 as [|x1 l1 N1 ND1]; subst. inversion ND1 as [|x2 l2 N2 ND2]; subst.
    split; [intros b Hb; right; right; right; exact Hb|].
    split; [right; right; left; reflexivity|]. split; [exact N2|]. split; [right; left; reflexivity|].
    split; [intros X; apply N1; right; exact X|]. right. exists pw.
    split; [left; reflexivity|]. split; [intros X; apply N0; right; right; exact X|]. split; [exact WB|].
    split; discriminate.
Qed.

(* [comment removed for export] *)
Lemma uc_pf_step : forall Wd RNG st LB m a,
  AHEAP AI L RNG st LB m -> uc_shape Wd LB -> uc_PF a ->
  aclient_addr CI LB SPA a /\ ~ in_ranges [(Zs, Zs + 112); (S, S + 7176); (OB, OB + 262144); (Wd, Wd + 32768); (0, 32768)] a.
Proof.
  intros Wd RNG st LB m a AH SH [HC HN].
  destruct (uc_shape_facts Wd RNG st LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  assert (TSP : ATOP <= SP) by lia.
  split; [eapply aclient_addr_weaken; [exact SUB| | exact HC]; lia|].
  intros (iv & Hiv & Hr). cbn [In] in Hiv. destruct Hiv as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [fst snd] in Hr.
  5: { apply HN. exists (0, 32768). split; [right; right; right; left; reflexivity| exact Hr]. }
  - apply (client_outside_blk L RNG st LB LB0 m (FB2 Fu) SP a AH FIN FNI SUB FUB TSP HC). cbn [ab_addr ab_size]. lia.
  - apply (client_outside_blk L RNG st LB LB0 m (HB ps S 7176) SP a AH SIN SNI SUB SBK TSP HC). cbn [ab_addr ab_size]. lia.
  - apply HN. exists (OB, OB + 262144). split; [left; reflexivity| exact Hr].
  - destruct WIN as [->|(pw & WI & WNI & WB & _)].
    + apply HN. exists (0, 32768). split; [right; right; right; left; reflexivity| exact Hr].
    + apply (client_outside_blk L RNG st LB LB0 m (HB pw Wd 32768) SP a AH WI WNI SUB WB TSP HC). cbn [ab_addr ab_size]. lia.
Qed.

(* [comment removed for export] *)
Lemma uc_keep_step : forall Wd RNG st LB m a,
  AHEAP AI L RNG st LB m -> uc_shape Wd LB -> uc_keep sp SPA Fu SL a ->
  aclient_addr CI LB SPA a /\ ~ in_ranges [(Zs, Zs + 112); (S, S + 7176); (OB, OB + 262144); (Wd, Wd + 32768); (0, 32768)] a.
Proof.
  ltac2:(KReplay.run1z (kr_t_U2cB_inv ()) [] "#003p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Ng002:g003hS11g004HS12O1g0069S13g006\S14g007:S15Q!s%1g007_S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<!sw$8DQ13Q14Q18O1O1O1pB1000Q!tX$8fp,2rcp,2AIp,1Lf4f3f2f1O7g00:\S1=f6f3O2g00<]p,2spp,3SPAp,2Fup,2SLf2O5g00>Yf8f7f6f5f4!sg+@`S1>Q12g00A;S1?Q12f0p,3LB0O3S1@Q!s9%1f7O3!td%i201bpB1120Q1>!sF%g00ARS1Ag00CCS1Bg00E4S1C!v&$!uz&DO1S1E!td$Q!s@&5Q1;!sC%FO1S1GO3S1Hf5O3Q1>g00ERS1I!t/%Q1H!tc'O1S1J!tH+Q!tC$EkS1Kp,2psO1p,1S!t/-5g00G\S1LQ!wj4Q1L!s%$!to&MO1S1N!wG%S1O!s/%!s$'S1PO3S1Q!tl&Q!tg,Q!tg/Rg00HAS1Sg00H[S1TQ10f8g00I5S1UO3S1Vg00ISS1Wg00ImS1XQ1X!uD/Q1Kf0O1f9!u:/!s%1F!tc,YO1S1Z!s2%[O1S1\O3S1]f6!tt3]!tt,!v{%KWS1^!yp$f9g00MDS1_f9Q1\O2!sb,T!sb%Q1H!s_%!s9/AQ1BQ1UO1p,2F1!t|$!{9$`O3S1aO3O1O2!s$%i212pwpB012!s:+!s$%!t6$2Q!y}-8!y}'!yx2Q1H!uK+!xl/Q!s<+RQ1S!tm$0f9Q1UO3Q1WQ!v}<:Q!vI%bf7!vI3b!vI0Q!vD':Q1_!s]%2S1c!vB3b!vB5bQ!u}1!uw5!wP%MaS1d!t2$g00O^!~L,O2S1ef7!~,%f5O5Q1Ig00QRS1fg00SDS1gg00SdQ10Q10O2S1hg00TDS1i!s9%Q1_!}#,:O1S1jO2S1kQ1_Q1k!s<$OO1S1lO2O4S1mQ1gQ1hQ!se'!|Y%_!s,%PO2S1nO4S1o!sM2g00TdS1p!s|$p!zv1[!zj,q!t3%r!sd2f:Q1cO4!s<2Q1UQ1\O4S1sg00VTS1tQ1hO1O3S1uO3!s$%f5O2O1O2f0!y\2:!y\>9!y\89!y\5<!y\E=!y\&vf:!y\3v!y\9=Q1_!s]%!|u4v!yY5v!yYG!uQ,:!uQ8:!uQ5=!uQE>!uQ&wf;!uQ3w!uQ9>Q1_!s]%2S1x!uT3w!uT5w!uTB!sg$!|$%Q1ef;!{o&9!{o$Q1f!yI'!zu+!zW+!yz4>Q1xO4Q!yQ-9!yQ,!v]'<!v]8=!v]5@!v]EA!v]&yf>!v]3y!v]9AQ1_!s]%!y04y!vZ5y!vZG!u?1>!u?5A!u?EB!u?&zf?!u?3z!u?9BQ1_!s]%2S1{!uB3z!uB5z!uB@!xt2?!xt&=!xtVBQ1{!xt1=!xt,!vK1A!vK5D!vKEE!vK&|fB!vK3|!vK9EQ1_!s]%!xd4|!vH5|!vHE!u7'B!u75E!u7EF!u7&}fC!u73}!u79FQ1_!s]%2S1~!u:3}!u:5}!u:>!xZ2C!xZ&A!xZVFQ1~!xZ1A!~P3QfD!vC5H!vCEI!vC%20fF!vC220!vC9IQ1_!s]%!xT320!v@420!v@C!t}-I!t}EJ!t}&1fG!t}31!t}9JQ1_!s]%2S2!u$41!u$51!u$<!x@2G!x@&E!x@VJQ22!x@1E!x@,!v1-L!v1EM!v1&3fJ!v133!v19MQ1_!s]%!v-43!v-53!v-<g00W4S24!#Cl&Fu!#C&+GO2S25p,3FUBO4!#DK$XeS26g00YAS27!sN$O2S28Q1>Q26Q1U!s9+9!s9&25g00[1S2:!t1$O1O2S2;!sS$_Q25Q1CQ18O1S2<!t[$\ZS2=Q1D!s>$L!s%-!#Nw'2>O1S2?!s2%@O1S2AO2S2BO2S2CO2S2DO2S2E!xY%28Q2E!xb2L!xb&J!xbVOQ1_fO!w=%!xi0J!xi+!tA+29Q2D!tJ2P!tJ&N!tJVSQ1_fS!tJ6N!tJ,!tA'2;Q2C!tJ2T!tJ&R!tJVWQ1_fW!tJ6R!tJ,!tA$!y`-1!y`&1Q1`O2S2Fp,3F1!y`%!y0$!yV$!x~$G!yV0!s9$H!sL'FQ!yQ0I!yQ'FQ2<O2Q!xg%JO2S2KO2S2L!xg&GQ2L!uw2Y!uw&W!uwV\Q1_f\!uw6W!uw,!tA'2HQ2K!tJ2]!tJ&[!tJV`Q1_f`!tJ6[!tJ,!tA'2IQ2J!tJ2a!tJ&_!tJVdQ1_fd!tJ6_!tJ,!tA$!xg+1SQ1np,3SBK!xY01SO2S2M!xX-!s8%N!s8'n!xW1O!xW&1n!xW/PO2S2QO2S2R!xW&MQ2R!ug2f!ug&d!ugViQ1_fi!ug6d!ug,!tA'2NQ2Q!tJ2j!tJ&h!tJVmQ1_fm!tJ6h!tJ,!tA'2OQ2P!tJ2n!tJ&l!tJVqQ1_fq!tJ6l!tJ,OQ2PfhQ1ap,4F1INO2!#:h&afqO3g00]7S2S!#95$2<O2S2T!#9|&0Q2!#Qw$S2UO1S2V!s<%!#9i&g00]XS2WQ2<g00^5S2X!sm/YO2g00^RS2Z!s=/[O2!#S`&S2\g00_2S2]!sH/^g00_YS2_Q1U!s9&`!zA+Q2[O2S2aQ2_Q2[!sE$O2!su'bg00`5S2c!su/d!sQ$!u?$2S2e!sp$!s7$2[O2!{P$[!sB$!sm,fg00`\S2g!sm/hQ2U!v4'Y!v4$!sU'ig00aBS2j!sU/k!sU-[!#<P$!sW+l!sh$0!tG$0Q!wC%!#6p&m!wC,1`!wC&nO1!w@,1Q1_Q2WQ1`Q!w6%!s`'oO2Q!w1%!s8'p!w1/qQ!w+%!sC'rQ!w#%1`!}K&!v|%pO2S2s!v@$p!sB$!v5,tQ2c!sh/u!sh$!ts$!sh%!s4$2p!vt&p!vt2vQ!vo%!se'wQ2n!v@'o!vo0xQ!vj%!sP'y!sP-p!s?$!sR,z!sc$0!t=$!vj'!#A>&{!vj-G!vj&|!vj/u!vj'G!vj&!s`'}!vj+!s8'~!vj-30!vj&!sC&31!vj'G!vj0~O2S32!vj$~!sB$!v'+33!vj&!sh'4!sh$G!vj0G!sh$!vj$~!vj135!vj&!se'6Q2|!v@'}!vj/37!vj&!sP'8!sP-~p!zV039!sc$0!t=$0g00ahS3!#8,&!uM'!#gw:!s%SL!s%:!sA>!s%/MO1S3;!#j~0!#a]'3<!s1,=!sJ9!s$GS3>!#:}/3?!wR$!v0,!v&~!v&$LQ3<O1S3@!tzE!s$AS3AO2S3BO2S3Cg00cYQ1DQ2!s;$D!zz'D!z&%1U!s?$!s<&2B!z3'!y;'E!sK&1DO2S3Fg00dAS3Gg00d]!s|%f!}U$0000i222HapB0122S3HQ3FQ3G!t3'!t$/!sF$I!#:u$!s%-gg00eAS3Jg00emS3Kg00fYS3L!z^%gBS3M!s1&kS3N!s1%hLS3O!#K@$2S3Pg00hjS3Q!sC%iSS3RQ!s%-g00j2S3S!vE%TO1S3UO1S3VO1S3WO2S3XO3Q!t@$Q!sk$Q3UO2S3Y!s:1TO2S3ZQ!t]$Q3P!s='RQ!t$$2S3[O3S3\!#=6$Q3K!sd1RQ3WO1S3]O2S3^!sB'!sr+Y!tP,ZQ!sp%_O3O3g00jQS3`!sC'[!sv'SO2S3aO3S3bg00k=S3c!#UQ&tQ3JO1O3S3dQ11!s3$g00kiS3e!sa$e!vF%lGS3fQ10O1f5!s;,eS3gQ10f3O2S3hf5Q!sJ&O4S3iO4S3jf1Q!so-Q!sj-!s_$4O2S3kO4S3l!s~'!sJ+2!sJ&5O2S3mO4O4O4g00mCS3n!sH$g00maS3og00nES3p!s;'o0S3qg00oOS3rQ3rg00ooS3sQ3oQ!sL&Q3qQ!sB$Q3sg010OS3t!sB:13S3u!sB;WS3v!v&$12BS3wQ10!#6U%xg012eS3yQ!s<&!y;$zO4g013LS3{O7O6g013lS3|Q3rO1Q!t49Q!t/'4NS3}!sq$5Q2>O1S3~O2S40Q3yg0151S41!sO%5TS42!vg$xQ!sX%3;O2S4!z#$!sh%MO2S44O3O4Q!tX$8Q!tS+!vA8!s=<!u%>Q3zg0167S45!uz&2<O2S46!tC&S47!tD'g016^S48!t2Z7BS49!uQ'6O2S4:!t2&!scA4:Q45Q!t_+O7O8S4;!v%[t!u4U46Q3yQ3z!tO'6S4<Q!x}GQ!xe$Q!x`$Q!x[%46!ux'!#;{'!#Yb$4=O1O2S4>O3Q4:!xbO!tO@4!u10!u+J:!s[0S4?O8!s$%g017i!s`,sO2S4@g018Kf0f2g019=g019WS4Ag01:7S4BO2Q1TQ!s6%Wf0f2O2Q4BO3dg01;C!v$$Uf1O3O4S4Ci234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#_X$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:Q!#:]12|g01;bS4D!#;-$!#b:%3!#EK'f5O2f2!#E/+Q!#LV,!uV$2_f2!#LQ/Q2UQ!su'S4E!sx&5!sx&2<f6O2f3!sx-!sG%4!#F{$4FQ4F!#=d-!so'G!#<w,6!s+$7!s+$8!s+$9!s+$:f0f5fCp,2Fuf4fBf:fGfHp,5FU256O9i2;7__arith!vs$;i2<9__sat!si%212<i2=!s9'30!s9$=i2>3H14!s3$>i2?2r1!s2$?i2@2q!s2%@i2A3H13!s3$Ai2B3H12!s3$Bi2C3H1!sM%Ci2D3H1!t#%Di2E2H!tF%Ei2F2r!s>%Fi2G2q!s2%Gi2H2H8!s2$Hi2I2H7!s2$Ii2J2H6!s2$Ji2K2H5!s2$Ki2L2H!tz%Li2M1r!s1$Mi2N1q!s1$Ni2O2H!tw%Oi2P2H!tv%Pi2Q2H!tu%Qi2R2H!tP%Ri2S1H!s1$S!#P<'!#hJ$!#O}&!#6D$HQ!#T+-!#Oj&2<!#Oj'!sM%I!#Oj,!s8%J!#K~,4K!#Oj'!sC%L!z0/Q4JO2S4MQ2_Q4J!#S`04N!#Ob'!s`%OQ!#SP-4J!#Dj$4J!#Kn04P!#OZ'!s]%Q!#Rt+4I!#Kn-4R!#OZ'!sP%S!sP-Jp!#OZ/4T!sc$0!t=$0Q2TQ2\Q2^Q2bQ2dQ2fQ2hQ2iQ2kQ!#Sp2mQ2qQ2rQ2tQ2uQ2vQ2wQ2xQ2yQ!#PV2{Q30Q31Q33Q34Q35Q36Q37Q38Q!#M<0Q!#M7+3CQ3DQ3EQ3HQ!#FJ4!#BM+!#AW0!s+/mf2!#B0+!#B<-f5Q3lO4f1Q3jO4Q!#AF%!#:P~!#:P%!#@[%`O2S4U!#:[1!#8RH!#:C$2?O2S4V!#:c3U!#:c&9O2S4W!#@@+8O2S4X!#:\M!#=_[!#<qKV!#<q<NO2S4Y!#<_pX!#<_8!#<2+Q4@Q4CpB212!#3w$!#4G$!#:'$6!#:[$!#:S$!#:K$!#:C9nQ!#:>:`!#:>3!#8wK<f!}j%f;fIfAfNfOp,5F1128O!#79$;!s+$<!s+$=i2T3H1!s?%Ti2U2r!#64$Ui2V2q!s2%Vi2W3H1!#7S$Wi2X3H1!#7T$Xi2Y3H1!#7U$Yi2Z3H1!#7V$Z!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!v_%D!s+$E!s+$F!s+$G!s+$!#7A$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#7}&!#5q$3!#3601S!#6|$!#g&%s!#>1$sQ2BO2O2S4Z!sH-2Fu!sG,1k!sG%[!sG+!$<U/!#V[17O1S4\!#Ue,4]O2S4^!t?-5!sv%_!sv/g01<?S4`!s~,!#E;+aO2S4b!#XQS!#WqDS4cO2S4d!ub-_Q4dQ1jO2S4e!#Q{$!tr1_Q1<p,2spO2S4f!tb$9O1S4gO2S4h!so1h!#9U%i!so0!$Ki$!sO-!s7$!sQ&j!sQ+!|,$!sn%`Q4hQ!u|%kQ!u%%lO3!sI1!sk%!sK%m!sK&nO3!#T8$!#T>&!xp1t!tQ%t!xp+o!sH$!xs0!sJ+!xs'p!v+&4^!sf-!x?&q!u\1F1!sI-F!tP%>Q26g01=IS4r!t'-!#]sRL!s%RZ!xxC!s$CS4s!vg,fpQ4og01?5S4t!vq0u!uH%u!vq+u!vq5!sJ+!vq'v!vq,!sf,!vq&w!vq4!sI,!vq-Q4r!s?,!ty,g01?OS4x!#CM%`fHO3S4y!#_;&`O2Q2s!#@w&z!#?8/!s[%uQ2<fXO3S4{!#_0&!ze$|Q2a!s^'}!sR&1Q2<fLO3S4~Q4|Q4M!sG&50!ss+1GfZO3S51!tP'GO2Q3!#CG&52!#8x&!#[~$!#@R2gQ10f2O2S53f1!#[T,5!#@3C!#UTV4:Q!#UO+!$,3%2S55!#Pn&56!sfA55Q45g01@@Q!#@j+DO2Q14Q2@O1O3S57!#Ut'S5!#=X+5!#<^IS59!vO'>Q26f0f!tp$:Q2_f1!z@&!sA&1!vV%;Q!#OK$!sA$!#<L4S5<f0f|!{2&7O!tH%!#<+1[!#Mk'!#K$$[i2\!s9+!#<,$\i2]!s9+!sk%]i2^!s9+!uB%^O3i2_1K!uC$_f0O1Q1SQ4p!s+$q!#6v+4d!#3/+!#7:24h!sB-!#6e6!sD,!#6X1tQ!#6B,tQ!#6&2S5=!tV$v!s+$w!t\0!|w,!t\5!sB,!t\7!sD,!t\2u!t\/u!t\2S5>Q!#7a1v!so%v!#3n&5?!#3n4!sJ+!#3n%5@!#3n+!sf,!#3n$5A!#3n3!sI,!#3n1!s?+!#5i/0Q5@g01@cS5B!ty0w!sU%w!zO+!tv3!sG+!tv'C!tv,!sc,!tv&DO2S5E!ty2!sL,!ty2!s?+!ty'S5FO2Q4tQ5EQ5FQ!#5p,JO3S5GQ!#5\<ZO3S5HQ!#5E0NO3S5IQ!#590\O3S5JQ52p-0!#5$9!#4a[!#3|G!#JW&:!#3}&jO2S5KO3S5L!#3x,M!#dQ,A=S5N!t@9Mg01AaS5O!sE7f4O6S5PO7!#4aHi2`4__p!#^:$`!v>->Q!#4f&1_f!u$'Q!wy%!$@y$>Q!#4m&1!sM$!|P$S5S!#\r$!#JI9`f0!yc,~!x|%~!yc+Tf!#z3$f7O4!#5A4!#54$!#5#$!#4r$!#4e&O3!#4b05A!~~0!|/,!~~5!sB,!~~7!sD,!~~2v!~~/v!~~4U!tT$D!tT0!{b,!tT5!sB,!tT7!sD,!tT2w!tT/w!tT0S5VQ!#4R1x!sm%x!#4R'W!~Z5!sJ+!~Z%!wr,!sc,!wr&X!#4O3!sI,!~T2!s?+!#4O2XQ!#4J1y!sP%y!#4J;!sG+!tn3!s`,!tn&YO2S5!#MY01!sL-!tq2!s?+!#4G+[!#4G%ZQ5[!#4G-LO3!#4D=\O3!#4A1PO3!#4>1^O3!#4;x!#Av@!#4204]O2S5!t}$9Q!#A|'!#4{PxO3S5]!#B_'^O7S5_!#Am+!#4n9PQ5_!#4NJ!#4F526!#4A$4]O2f1!w~%!#4T&GO2S5`!x-%aQ1Sf3!sX,1!sX%!sB$bQ!#4g,!s[$cO2S5dO2!#4hD!x5$p+01!$%^$!s0$!#;q'e!s5$!#4sg!#3?'!|M,!#3?4!sB,!#3?6!sD,!#3?1x!#3?-x!#3?1f!tL0!|$,!tL$S5g!tO0!sE,!tO7!sD,!tO2y!tO/y!tO-S5h!#4f2z!sk%z!#4f'i!~v5!sJ+!~v3!sc,!~v$!#4c3!sF,!~p2!s?+!#4c1!v7+!sG,!v7&j!#4|2{!sH%{!#4|;!sG+!u+3!s`,!u+&S5k!u/2!sI,!u/$S5l!u2,!sB+!u2%S5mO2S5nO2Q5BQ5kQ5n!s/$lQ5mg01BES5!#it$!$B`&=Q1D!#Wa$5pO2S5q!}13!|<$rf|!t6%|Q1_Q5r!#>c%s!uA-!#VFI!$6f>S5tf}!t6%}!uF$S5u!}[$12_i2a1z!|D$a!tm+Q2Y!tn&v!v~-_Q5v!tn&w!tn$!#mNL4HQ4KQ4LQ4NQ4OQ4PQ4QQ4RQ4SQ!#nJ2!#mxv!#9]+!#5\,!s%+gQ3JQ!$1z&g01BcS5x!s1%CLS5y!so$<O2S5z!$35,]O1S5{O2S5|!$2{'!s]$Q!sX%1`O2S5}Q3^O3S5~!sH1zQ3YO3S60!s=4[O3S61!s7'}Q3aO3S62!$Jw&Q3cO2!u%2!$4V&N!s+$O!%,V$2S63Q!ti5}Q!$6L,!tD,!uL%VO2S64O3S65!t$063!$5X-!s\,ZO3S66Q!tl,!tn+!$5:&O3!#qj753f5Q3i!#qF$!s>%!$4<45Q3mO4S67O4!#qh[!$+L_43O3Q4>!#pQN!#?9\3!#?9&cO2S68O3S69Q49Q!$0hP!sr$69Q5K!u+,7!u+Z!#M297O6S6:!#taF17O2S6;Q49!uR&3AO2!tdL!ueA>!$/>06<!sua1!xs'x!#CR$6;!#s<2!s}W!#Q_%!#g-I!#fb75Q4=O1S6!$GkKS6>O2S6?!yR$0!#uR38!u<[5tO2S6@!zQT!{<&sO2S6A!xk+!#w$&!#w+\!#FS3!s%'!$1J'3!$1J+5O2f4!$1J-!#<u&5!|~&B!#G'-Q6B!#T8%O2Q1>f7Q26f3!z|%2!t'&6!$,9%!sl$6!#F~$6Cf5O2Q26Q6>f7!#=V'5tf6!t'%6!#?2%!#GD'!s+A!#xo=!#Gt'3?fIfH!#?Y%!#uo&p+01\fNfOfXfZfwp+01@O<!#Gn9U!s+$V!s+$T!s+$W!s+$X!s+$Y!s+$!#xU$!#xO-!#xa$!#xU:!#xO-!#xa$!#xU:!#xO-!#xa$!#xU7012_Q4bg01D5S6D!uf%4a!#Pa-N!#Pa?^!#Pa3R!#Pa3`O3Q52!#ko4!#:-$!#9x+!|;@z!#5E+4a!#5E'!{J;Q!$2V%aO2f!$4>$;S6!vP%!#LZCf0O7Q5me!#<g$!#Lf7h!#H/,!#Jy6!sD,!#Jy1z!#Jy-z!#Jy-6F!t-0!#GL+!t-$S6G!t12!sG,!t12{!t1/{!t1+S6H!#L&2!#GH'!#L&%6I!#I|4!#Gl+!#I|1!sc,!#L&8!sF,!#L&1!s?+!#L&8h!sG-!uq&JQ!#v71!#HA'!#L&:!sG+!u+3!s`,!u+9!sF,!u+2}O2Q5u!sZ&!|+-P!|+@`!|+4T!|+4b!#Yg2!#G`2Q!$T@+Z!#F5%K!#F/964Q3b!#D[J3h!$7;-S6L!#u~-!#['|6;!}}'gO2S6MO3S6N!#[-Y6NQ46!#BpM!tmO!#?E'!#>b$S6OO1S6PO2S6Q!#]/%!#w8&S6R!#D:p5O6S6S!#>ED9g01D^S6T!u09!#Qw%~!#@T-UO2S6V!vR+S6W!vU-5!#>yX`S6X!{#1>!#=X%2!xT&Y!#>F0Y!$Bb%O!$_~$_f3Q6PO!#yb$Q1>f5Q26f2g01EAS6Zf4Q6U!}e'>Q26f3f4O2S6[Q2_f4!#z@2!#>%B`S6\f0Q26Q6ZQ!$0d%!vM-!%'S$!s$&2!#3x$O2S6]Q4fp+01E!#{8&!s-$Tp,4SPABO!$7X$!#_5I!#9K5!#7|$!#5R+!#7|1|!#7|-|!#7|,^!sh2!#W5+!#oZ$6_!sk,}!sk/}!sk&S6`!#8g2!#ob+!#8g%a!#6a4!sJ+!#6a%5T!#6K3!sm,!#6K1!s?+!#8Q6!u=%!sI,!u=&b!#8S1!#B[$2!#ck%@!#8Y:!sM3!#8_1!sl4!#8e7!sL4!uF1!sE3!uL,!#8x-R!#8x?b!#8x3V!#8x3d!#8x5!#8{4X!#8{,!s/%\Q3aO3O3S6c!#9-=!#9a'b!#VnL3k!#990df1Q3h!#94x!$[Z+!$0'$6e!#9'ZeQ46O3S6f!#9-K!#8-r6O6S6gQ!#6z/!#:QV6e!#YU+6;!#;R-!#7y3!#OvY`S6h!z04>Q26f!#oF02!#7x24!#7x+S6iQ1>f6!s\$Q6Zf5Q!#9}$!#5:%TQ!$[0%f6!sl%3S6k!t4&4f5O2S6lQ2_f5!#88>!#OAB`S6mf0Q!#7m$,2SLp+01G!#7r7p,3ESL!$IE6!#7xK!uI$~!#6m-~!#6m'n!sH+!#35%lO3S6o!s90nO3S6p!#7>1p!#r61!#7D&!$4m$SQ5e!#5-/!sQ0!#5-;!sL0!#5-4!sE/!#7T2!t~'A!u9&r!#mz1p+01B!sf+B!t~+s!#7L7!sP/!#7L5!so0!#n7&6t!uG5!sO0!#n=$6u!uJ0!sH/!#nC%6vO2S6wO2S6xQ5BQ6tQ6w!s/$uQ6vQ!#nA$4l!{d+Q5tf0!{e%!#Y{$O2i2b1!$x_$bS6y!sY&2XQ4hQ5pO2!sa/Q5r!sb$Q5r!#W`'012aS6zQ2S!$IA&!$^V'Q4h!$^T-!$Ia'6{O2Q2Z!s6,|!$eG-]!sn,!$^H,6!#?H$Q6|!$^E/Q2c!sU,!$^=,!sU%6Q6|!$^=/Q2g!sU,!$]c&6{!$^5,Q2j!sH6|Q4h!sH+6{!s:&1!#o-O!$^R~!$^RD!#oX/!#o[6!#=#4!#o@&5{O1S6}O2S6~!#mw0PQ3^!#lu'64!#lx,aO3S70!#na=5|!sq'^!#>?3Y!#>H3[Q70O3S71!#moR3hf6Q3m!#mo-kf2!#mo16!$G\%6O2S72!${,$!#mvZ!#e1azQ49Q43!#d~H3!$v;473!#=-C!#p#a!#?q&6MO3!#p26:O3Q43O3S74!tg'!#p5w!#mX%>O2S75!#ki/S76!#@N:8O6S7!#SvieQ!#SV478!#BNp9O6S79!#E6F4=O2S7:!v#$T!tn'VO3S7!v5,<!#n}b!#3W$!w9$=Q49Q7!#lg&S7>!#WirYO1S7?O2S7@!w+%7=!t;+A!|s`!#ns%!$6/&68O3S7B!}%H7BQ45Q!#nv,S7C!#ny-!#n{Zi2c4__x!sF%c!#F?$i2d4__p!#<Q$d!#7\;!$z?-!#mm'!#;i/!#og&!#WV$4gO2!#oo+2O2S7Df7!#or33>f4O2S7Ef8O2Q!#G/$;Q26f8Q!#F}%26f8f9O2S7F!#Ga%8Q7?O2!s:%G!#>s+1_f7!#pe$7H!#=[$7H!#o_P!#oeHc!#GV$!s+$d!#GY$3BfO!#CZ%,2lo!%>$,4ffPfTfUfd!#Gi15LO!sU$3LOCO?!#Gq4i2e2r!xI%ei2f2q!s2%fi2g3H!x\&gi2h3H!xo&hi2i3H2!$UK$ii2j3H2!$Uk$ji2k3H2!#lV$k!s+$!#q3~!#q3iQ4kQ6D!$eC$!#U~-T!#U~?d!#U~3X!#U~3f!#p~$!#oVHS7IO3O6p+01Bf0O6Q6v!#o`5!#Ia,nO3S7JQ5BQ6sQ!#GT>nQ!#G,,!$gX$5pO2Q6z!$~@$!$hU%!$~=-SL!$~=1!$hy&7KO!$~=%!s8+L!#Fk/!sv/!#Fm,7L!|8&L!#Fm2!sW/!#Fo,!sW%6Q7L!#Fo2!sW/!#FO&7K!#Fq0!sJ8L!s<$!sL+7K!s<%Q!#Fu~!#Fu~!#Fu:!#Fx3!#Fe'!#E{4!#\_/!#E{1\Q!#Fp&O!$6[?!#G~&6}O1O2!#Gx2!$6a,3XQ!#Fp&!#]mM72!#Fl-mf3!#Fl17!#Fl%7O2S7M!#FlH!#E,~!#]~&3yQ!#Dad76Q79!#@uD!#C-r:O6Q!#B=F!#A]D!#@j,!#B#V!vf%!#aX'S7N!su+!#@82!$07_ci2l4__x!sF%l!#@@$!#@8A!#@;17!#@;$7!#@;8!$0|$7Df8!#@%65!#?M$!#?^%5!#q;0<Q26f9Q6Zf6!#q6+26f9f:!sY+9!#@9$:!#`U'8!s<%!tZ$3!#@J/8!#@J%O!#78%O!#@JV!#@PNl!#@VP!#n6$!#@[D!#aT%!#>d$!#aT4e!s+$!%B=$g!s+$!%>3$i!s+$j!s+$!#@2~!#@2qmQ6D!#:t$4aQ!#>iEn21110000102!s/$!s'$!sF$R!sF%0!sFB1!sFb0!sFvQ1SQ!%-1%SQ4[Q4_!#dy2!%,G,!#uC1!s?+!#dm-g01E^S7P!%oV-v!#h[%t!%oVUyQ1_fy!%oV5tO2!$uA%oQ5=!t=/w!t=&uO5fqQ4uQ4tQ!$r8%f!t]$!uY$g01F9S7Qfx!s7%W!#43&!$s++!|T,!#dA+!#fi%7R!sv,0O2S7Sg01GjS7Tfyf0!#3Y%!#3?$wg01IZS7Uf0O1O3O2i2m2a'!w`$mO!#vL3IO3S7V!#GO=YO3S7W!#GR1MO3S7X!#GU1[O3S7YQ52Q59Q5<f0f}!#m,&O!$z35!s+$!#lrE4vQ5>!y=%5@Q5U!wB/y!t/&wO5f0Q5CQ5BQ!$i$%!vJ$xO2S7!z-$7Qfz!s5%[!wC3!v{%7SQ7Tf{!vl2yQ!vg,!va'S7\O2S7]!$Xx$7ZQ7]Q4tQ7[Q7\g01KES7^Q12!s%$!&1K%f0f!&>a%26g01K_S7!uV$!$hy,_Q!s9%g01MOS7`!tD$2S7a!t^%!tK$0Q1HQ7P!%v]&Hfz!#8j'7_Q1HO1S7b!$ke,_Q7bQ7`!s@$O2S7c!yc%dfm!xq/K!#M??[!#M?3O!#M?3]!$??%!vs%!$hwS!$u&+!$v?=5^O7S7e!#>dH!tY&5RQ!$t0$5dO2S7f!#;?4f!#s/$!u@$!zeQQ7deO4O4!#OJ4SQ5DQ5V!zq&XQ5f!zq/{!zq&y!zq%Y!zq$i!zq,zO2S7g!zq&|!s5%h!zq?}!zq2{!zq8iO2S7j!zq&gQ7j!zq$hQ7iQ!zl7}!yo-!zg$!$@u'!zOA|!s^,b!$B\+!z7'kfo!z7/M!z7@]!z74Q!z74_!z7b!$nF+!ypSaQ!ye=B!yeXk!ye=gQ5h!ye&jQ6F!ye/!#6a&{!ye$!#;s%d!$El,!$l}$5BQ!$E+%!y{$|O2S7l!y{&~!s5%m!y{>!|3$!y~2}!y~4S7nO2S7oO2S7p!z%&lQ7p!s/$mQ7o!z%$0Q7n!#WA%6Zf|g01O?S7q!y8%r!yd$!#;W3Q7!#x7%7r!#;Y's!uE+!sD$S7tQ7Tf~!s3&uO2S7v!t{+|Q7UQ7rO1S7wO3!t_$sQ7v!s/$tQ7u!th&10!u{-!v+/!&B8'Bf2O1f1f0O3!#{I$!{V&f1!uJ+!vK$Q!uH'!#74$Q7xQ1_!s^$2S7y!vg%i2n1n!vY$nO2i2o1A!s3$oO2i2p3cls!s5$pQ1D!tm7!td/E!t`,A!t`6f~!t]+!}J%Q7zQ!tT'!tO'!tJ%!|i%!t=,!t40!{>%!t7&@!t7'!}h&!t:'}!t:+!zC%Q7{!%JX&!yX'!tC'Q1G!#3D/~!sy1!xc/!$}G$7|fq!#^I%!$n--5r!$<]+!$mq-!th2~Q4!#47%!sT%Q7!$KF&!}t$_!tc$!$m;&5v!$>C+!$l}~!$l}~!$l}8!s%%!$k$663Q6~!$i~+~!sC44O3Q!#|57K!#]A264!$;3%!t2,7!$jy,6~O3S7~!sl&O!#\9E!s+-7Mf7!%]P,!s2/2Q3k!#\]-!#\X/3!#\z$7Q!%xJ$!$k9~1!%nY&!#z,2WO!$k9~!$k90W!#sR$80!$=7Y80!$k-g!#tp@5!#vJ/!#^lG!$j'a5]!tA1!sr_!#{$$44!srg!w;%7=Q!#yX':!s}3!x{X!tq%!z@'!#||$55!y2$O3S81!y-H81Q45Q!%1>'!$iX0!#`I`!s+$!#`A&!#4^:!#_n'!%nW+f7O2f6!#_u37H!%u/+1_Q7H!$ib-Q7Ef9O2Q1V!#__%4Q1G!sm%Q7FQ!#xu&f7!#9++8!#9+&8!s}%Q82!#y9$!&;u$!#y'w!#_Y%f0Q3B!$iv$!#_R5p+01!&=z$fNfOfYf[fx!#x~D!s+$!$j2~!$j2rQ!$j,8O!#J[?_!#J[3S!#J[3a!#x,N!$h]%7|!#Ht$!#Hx%g01Pl!}l$wf|g01QHf|O1!sF,!#I@26GQ6H!#I@$6JQ6^!#I@,!#Q>%3!$e-$!#IC,h!$VI,!$iZ$4tQ!$U`%fQ1ef~!sw%7Qp+01!$V3$!#I@@B!#I@0!#F-%!#PC3O!#[q1Q!w8@a!w84U!w84c!w8&XQ6\!$Iz'+01F!$Iu7!$Zi^6_Q6`!w/&bQ6n!w/2B!$G?+@!w2,!$KU'!$VC/j!w:+q!w:+!#H7$!w=-C!s8+!w@@D!w@5B!w@FS!w@@c!w@4W!w@4e!w@&hQ!$N<5H!wE8!$N<d6oQ6p!wK&rQ7J!wK2D!wK,B!wK%!v2,4l!#Nd$!w^&!sN'C!w_+C!#On&83!w\0CO2S84!w_,E!s;+5!wbBF!wb5D!#RA486O2S87O2S88O2S89Q5BQ84Q88!s/$5Q87!#MT%86Q4h!#R,94h!#9A$4h!u=+:!u=+!sD%!tc%E!s3$O2S8;!tg/CQ7UQ4hO1S8<O3Q4tQ8:Q8;!yJ/UO3S8=!yM>eO3S8>!yP2YO3S8?!yS2gO3S8@!$^1E!$#j-bO3S8AO3S8B!#~k1!#IV1!$oV$!#~n&4!#IC+!#HpE!#B,D55!$@e4!#FFY6g!#D:A=!$@<+55Q!$lK,!$\Lb;!$>n08C!#E>e4:!#E>'!$E@+8D!#EAf!w?+MO3S8E!#E6HEQ45!wi,!#E6+!$^lX!zh3!#Cs$1!$oD54Q6Zf2!#}/+6l!sS&3Q7?O2S8Ff5O!$oV&4!#}u$4gO2S8G!#D=%G!$^M_f0Q6]!#Cf-4f!#Ci,,!$=b<!#7?O!$Y00!#56'f0!#7Z%aS8Hf0Q8<g01SDS8IQ4hO1O6!#@W8!#7N,n!#7N$83Q!#5a?!#{A$!#5c7!$7<$2Q2!%{Y&!#5g%J!#7~+!sH&!#5i%!s5&O2S8K!#5k2!sB%1!#5j%JQ8KQ!#5[4!#5L$!#5=$!#5-8!$l<7b!$k{E6cO!$54E!$kf$!$5#,!#5IL!$2H[!%?yB!$Lp%;!#4aK!#44D!#3T,!uD;!$2,+5!#P\h!#PP6!${I&!~[06Q26f5Q6Zf3!$0d/5f6O2S8LQ26Q8Ff6O2Q!$i{$8L!$KR%!~KC!#OOH!~W7!{g&!~\F!#B{%;!~bWnQ!~J$!|;+Q8I!|E'!~N8!$+Y'0!$'qA0!$,AA!sF\0!sFvg01U2S8M!w2$!'V5+xfwfvfuQ1QQ1HfsfafiQ1!'79$QQ1HO3S8Ng01W5S8O!s<'2Q12p-0f0g01WQS8Pp-0f2Q3GQ4Di2q1pn0112b!tN$012q1012pi2r7ab_kindi2s7ab_addri2t7ab_size!s[+13012r12s12ti2u1e!uQ$uS8Qg01YBS8RQ1Hf0O6Q4Dg01Y^Q4Df0O2S8S!xi$Q!v%%Q1IQ8NO1eO=Q1S!{{%Q7_Q1QO1S8TQ7`!s1$O2S8UQ7b!{t$Q7cQ8T!#KU$y!#Dz3{Q4}Q4~Q50Q51Q52!#hqA8Rg01Z=S8V!#E0&O2S8WeS8XQ8W!#jRA8RQ!s^%!&HL%8YeS8ZQ8Y!#k\A!s^+!&uL%8[eS8\Q8[!#k@A!t>-1`O2S8]eS8^Q8]!#3]&!#ycTN!#C1]!$\6%PO2S8_O3S8`!#fR/S8a!#G3I!%O#&!%Kj'S8bO7S8c!#7/'8c!#{PO!ya'f!tm'df!yZ$eQ26Q5c!zG%f!#Ol$!#Bd&!sO%gf2O2S8h!#7F'!y#%i!sf%j!#6b,!#|N-,2Fup,1SfO!#|M&!t$'n!sB$!zv%25!'+7$O2S8k!$>I$!$>=:!#^>@!#^2@!#]~@!#]r=!#7VDi2v1!t]%vQ8kQ!#4W3y!#4Y$Q1QQ1aftfbf5!#4W,aO3S8lQ!#4R'8QQ8RQ1a!#3,%Q!~y6l!~y/8U!~y$aO1S8m!vq%1_Q8mQ7`!s<$O2S8n!~y'!$8N4!$8?$!$80$!$7y$!~yB!~`G!~LG!~8G!}|w!}6L4U!}64oO7S8p!}6,p!}6S!|z%!|h%`O2S8q!}+%r!}+%!|p/!sE$s!|p%t!|p=1!|p>1!|p&F!|p,u!|p~!|p}!s+$vQ8u!|k5z!|m%Q1HQ1afufkf6!|k'H!|k&v!|k'H!#>?,Q!#>:&4DQ10!s9%4D!#>H$n0112a000300100!s'&!#>Y6!#>87!#>3$!}|Dv!}|/7cQ!}t'8nQ7b!}d$!&4^4!&4O$!&4@$5J!}d~!}d~!}dP!#xmE!#{u+!}V%w!}V,w!#;fU5`f1O2Q!}I'!#;a$!|J$xQ8tO2S8y!}B>2Fu!}C425!}C22Fu!}D%z!}D~!}D~!}D&z!$N/P|Q1_f|!$N/5wO2S8{Q1W!sU$hQ!$48%hf0!t+N~Q1_f~!t+5!$HZ,[lS8|!sU&0O3S8}!$Hc'g01\IS8~!sD-9!#h2%i2w2iv!y?$wQ4Df0!tq[p!&+H$!%8$%!tw<Q8}!$=j+!tS'!t?,1!t?QB!t?&B!t??!v3'1O3!$5`+!v'+1!%Lf$!ur&!tS$3!tSQD!tS&D!tSG4!$9j&!#r7+!tY+4!tY&1!%=d$hQ1m!'z^$!s6+o!s62r!s62!td-F!td&!'`z$O4!sP2s!s6$4D!wG%!uv%1!tE,6O3Q8O!u{'h!x&+!u^$!u2+D!x0&Q4Di2x2HrpB112x!yd&!up1Q1m!uq%!#pI-!uq'!sC$!ur+!#py0!t=/!%NR=!sM/!%>+5!sl0!%@J;!sL0!%@J4!sE/!%NR-Df?!u+3E!sQ+E!u+'!#oz,X!#vF?h!#vF3\!#vF3jO!%Ny%!$g<9!#aP38B!#aE3S91!$:A76d!&p_2!$9z7!%7d&!%Nl'92O!%NgZ!#aKB4>!&<:,!s+%XQ5KO3S9!%|~&1lO2S94!$85~!#b|'4>!#G[&95Q77O7S96!#oqfX!&>d$97Q49Q6e!#s,I!#q=g6e!#q=4!s}+79O8O8S9!#dEfB012di2y4__p!#`k$y!{,=>f5Q2_f4Q1_!#oq$1jO2!xY$!}S,f3f5O2f7O2S99!#K$%5!#Tr$9:f2!#pY-4!$n\$5O2f<!#dU-S9;!#djX!s+$d!s+$y!#H1$!~S%M!%Q^$9<!tG$k!s9$O2!s,$!#V7%!$5^5f9f7fh!#pl1!#@6$!#e0G!vk$!%PA+!#5x2!#4A-!#5x5!#4`/!#5x;!sL0!#5x4!sE/!#5x,!t]7F!sQ+F!t]7!sE/!%N]'9=!t`5!sO0!t`5!sE/!t`'S9>!#>-%!tc3G!sT+G!tc7!sE/!tc,?!#8%-ZO3S9@!#8+=jO3S9A!#8/1^O3S9B!#821lO3S9C!#Lu~!#LuY!}f4!%|w2!#8~5!%IR22Q53O4S9D!$L[$!sX/g!#Bv$2S9E!''l/!%aP-9FO4S9G!%s\|!%CD%\O2S9H!#9a%IQ49Q4Y!$#-G4Y!#:P+9IQ!#:7/S9J!#7XB!#P?9!$g}:P!t[G9I!#:T'KO7!v:^9HQ!&Rj&!v++S9LQ6S!#<e/6g!#8{O!%$u&!#8a8!}<$5Q!%rU/5Q!#>4%M!}?%N!~/%f3Q5S!}p%5bf4O2O2f6!#8$?!#7n;g!~E$!#3$-g!#7m$!'[Y$fSfO!$=t&Q4D!#RN~!#RN}!%sA6!#6Z$!#5F/!#6Z4!sE/!#6Z+O!sn5H!sO+H!%_%&9P!sq0!sH/4sO2S9QO2S9R!#7N%!st0I!sR+I!st+S!#7&-\O3S9T!#7&=lO3S9U!#7&1`O3S9V!#7&1nO3S9W!#7&~!#7&\Q!#Ie;!&K4&66Q61O3O3S9X!$+a85!sP,70O3S9YO3S9Z!$+g3S9[!#8,?!%:k&53f3Q3hO4O4!%;#+!s+$9E!$,7-S9\!$,FP!#61[!#4~H!#HF$]Q!&B'0!#I%E0Q4UO3S9^Q49Q9H!#KC~!t;$!#9wQ9^!t`56SO8S9_!#I@U!$-S1!#7:&2!#7:$2Q!#7/$Q8yQ1>Q!&&+&!#I-$`!~}%!#7/3!#H7<`f0Q4Dp+01ip!#b]+Ufa!#6r~!#6r~!#6r8!#5[,!#5/-!#5[$`O2S9ag01\fS9b!#m3&FuQ25p+01J!+3D$f0Q!#5E4!#56$!#5#$!#4p$!#C38!&j^x5LQ!$f&X5LQ!#Ts8!$zwQ9N!$zw=Q!yb%=!%1EO7!w|,!$30d!sf<xf7f0f2!t<&R!#=-'!#a7&6!#a716!#a7:G!#a7%G!#a7&!sP1s!s6$!#a7,!t3/7!t327!t3;H!t3&H!t3'!sP1s!s6$!t3'!#=b%!t3'8!#bB+o!#bB2!#Nt-!#bB'!x0$!#b<:o!#b<$!#Q7-!#b<+o!#b<;!#PL/!#b<'9=Q9>!u#%A!sX3!#AJ/!sX%!#OV4!#OG$!#O8$9C!#`8>!#_j9!&^w$!s7%k!#_u-O4f5Q!#_P~!#_P-0Q8_O3S9c!#:uK!#^Fa9c!#^88!#\hl!s+$!#\`Hf3Q1P!zy&!#\H-P!&uo$Q!#[{rO!#[{%d!z-$1S!s:$!#K5$O!s6$!#[{;P!#[{j9?Q9O!#ZO9!#Hq-!#Xj5!#IZ/!#Xj'e!s|$PQ9R!~^+!s~3!#;<-!s~6!#Id/!s~+f!#;8G!#I&~!#I&q3YQ3_!#ki%S9g!sE&!s/+!#l9-!&N+'S9h!sN'h!#H{-O!%#c;!#H|1!s6-!#I%0!#Hl$!#IH,!#I-+i!#H|F!#F\WV!#YUY4V!#4U%j!#YX,k!#JMv9j!#I\/!sSB!#Jl$V!#6:K!#[:P!tJAH!#Z;1lQ!#[:>9L!#JjG!${{,!#Jl0!#Jif!':~&8g!~@%mQ!$BG'2!#6r$1O2S9nQ8x!#=`,f2f4O2S9o!#7['2!${m/!sg'4]!&g@$!sM%8iO!#KT_1S!#[E&c!#[G~!#[G~!#[G:9SQ9aO!#lh5J!#7-'J!#Yl'p!#L,/!sH/!#L,$q!#8C'!sq0K!sO+K!sq+r!#Z_-^O3S9s!#Z_=nO3S9t!#Z_1bO3S9u!#Z_1pO3S9v!#8[~!#8[f!#YTI!#Y:$!#YT1!sJ+!#7AH!#5p~!#Y1I!#X{$!#5p6!#W<e!#3?$9nQ26Q8qf!~h+!#3%&8s!~X\k!~X'1fUfd!#W,~!#W,~!#W,C!}U/!}~%wO2Q!#V}'1SQ1np+01Lp,3SBKf0Q!}b5!}S%!}D%!}5%!wg&!#V|j!'OqH8`!#>Q,x!y},x!$A1P!'N^+8d!#J,$m!#VY:Sp,1S!#VX~!#VX]9f0f4!#VX9rf8!#U;:I!#U;%!+o8%4!sP2s!s6$!#U;'!sy/9!sy;J!sy&J!sy'!sP1s!s6$!sy%!#V4/rf:!#V4+r!#V42!#KI-!#V4Hr!#V4$!#U&-!#V4+r!#V4;!#LZ/!#V4+!#L[&!t4%5t!sQ'9QO!#XO'C!sr3!#LN/!#VN%!#LID!#Qw'!#Qz2!#VN<!%#x,f4!#9]:k!$7:2yO4S9z!#VkZg!#VkL!'/jGL!s54!s8$6!,<m1!s$9S9{O2!t6'qO2O3S9|!#GH'}!#kz[95Q6:!#l`x!&G$%!#X^'!&Fb/!#Xc$S9~!%#C[B!#X`+i2z4__p!+;t$z!yu<1>f4Q2_!%~D$9{!vf$S:0!#<S&6[f6!#HG'3>f2O2f8!#Xy3S:1!#X|E!#Xv/!s+$z!$W+%B!|?&Q!$u[$26Q9{!s6$!#X{$Q!#Xw<M!#Xwkf!#GS%!~J/IO2Q9`!#5^,!#X92!#GH-!#X95!#H1/!$6A,!#H6'!t5%JO2Q9q!#5r,!t53!#=W-!t56!#HM/!t5'!#=YF!$3M~!$3M^!zc-!#X{&8A!#Xp$:!#{9&:!$F7-:3O3S:4!#6$'!$2g[!$0GI|!#UZy9lQ6S!#U,?6gO!%6tc?!#XC/S:5!#UR+:O8O8S:6!$1][!#3t;>f2!#BP$!#3c$S:7!{N&5;f4O2S:8!s3$bf!{#$Q!'<:$!sO$9f8!#3s0:!#3s9!#3g;!|'%k!$1r%!s3&1k!#3q-k!#3q$k!#U^&Op+01O!%4:&!#Ua~!#Ua~!#Ua1r!#3}/KO2Q9wO2!#Us6L!vG+L!#U$&:;!sd0!sH/!&iZ%:<!#Us6M!sO+M!sq+=!#Us-`O3S:>!#Us=pO3S:?!#Us1dO3S:@!#Us1rO3S:A!#qU5:!#dn3!$?m2!#T>&!$?n$!$?B-O4S:B!#3V\!#?o]!#aIF!$Q0':C!#3B$!t9B!~L/g!~L%D!$='j:7Q:8Q:9f7!}g1E!}gG!}a/U!y@$!}T,UO2S:F!s0$!#T]$=f7fkO!+?x$!#>+S!{+-!z[/!{+'GQ!zL5!z=%!z-%!yw6!$Fn8!yy&!#[I81Q9E!#Hj0O4S:H!y~[!&Fm83O6S:I!zA|!&`/%!zA'Q5P!#gn1S:J!yrH!yl>>f1Q2_f0Q!#Ek+!x+$f1!'{q$f5!y|'K!y|4!yv>4sO2Q!yi&f=f7O6!ybW!#U4x!#9d$012xf;f0f6!#U89!#T,,K!#T,%K!#T,&:!#T,1:!#T,+!sg8L!sg&L!sg';!sg2;!sg&!#Tl/!sg-M!sg&!,AZ%4f<!#U-+!sM-N!sM&N!sM&S:L!#UK2!#G[-!#UKG:L!#UK$!#T#-!#UK':L!$jc0!tT$OQ!,DQBp+01PQ1\O3S:M!uN$O!,DW0:M!,DW7!s^&_!sf+!,D]2:M!,D]3:M!,D]9Q4Dfq!u+,P!u+%!%@{$1U!s+$=!#];$O!|#'f!u0$N!v$+N!%&\%\O2S:N!vk0i2{2SH!s2${i2|2W!}5%|Q1=Q1U!sm'!w2%!s6%!#6'-1!+zW$!s~$O!#?&1!#XX&!tU/!$kp=!t|0!#LL4!sl0!#~n&:P!#@B4!sO0!$Kc-!#89$!sE/!$Kc':Q!w,%I!u23OO2Q9d!$kl0bO3S:R!#@7=rO3S:S!#@71fO3S:T!#@71tO3S:U!#[>I!#ZM~!#ZM+z!#Y@&!xB$!'HO,:!'8S-!#WCh!s+$!#W;F!yr&!#V^iW!#V^'!{7%W!#Ik$W!#V^<S!$eT{O!zM+O!{\7!sE/!{\,X!{\5!sO0!{\5!sE/!{\,Y!}A:P!sT+P!tc7!sE/!$g9<!sL0!#Ig%Z!tc0!sH/!#BT&[!#XL;Q!sT+Q!tc7!sE/!tc+!}l-dO3S:\!}l>!}B$]!}l2hO3S:^!}l2vO3S:_!#Y0~!#Y0l!#X\,!#LJ%F!#L['9D!#LN0!#LK\:WO7S:`!#XTp!#4b@X!#Le1a!#Y%?!srA!$y0'!$cD&!s},b!#Yal4X!#|4'!#Y^/!#Y[~O!|d%cQ!#X|Y21!|[$S:d!s6+1kO2S:e!#6='21O2!s,$p!#Y&-U!#Y&~!#Y&~!#Y&8!#510!#3r/!#51%f!#51/!sH/!#51&g!#5|6R!sO+R!#7^6!sE/!sn%!#YR6S!sL+S!sk'!#5P,fO3S:h!#5P=vO3S:i!#5P1jO3S:j!#5P1xO3S:k!#YO@!#XsD!#3/,!#VsmcQ!#V_T[!#V_'!#>H$[O2S:l!s0$p!#V_'q!#V_e!wh/!x6&!wY5!wJ%!w;%!w+6!#V\1!#U{[:IQ!#CR/!#TKn!#C-%!#T2M[!#T2%!w<%!#T2~!#T2`!s+$!#t=$!#N'$Jf2O8!sf,!#PUBQ!#PU%mp+01N!#PU2m!#PU;Q!#PU%Q!#PU7m!#PU4m!#PU:!toBR!to&np+01O!to3n!to<R!to&R!to8n!to5n!to8!#5-%!tl;T!tl&o!v&$!tl3o!tl<T!tl&T!tl8o!tl5o!tl2!t^31!t^%U!t^&p!uq$!t^3p!t^<U!t^&U!t^8p!t^5p!t^0Q!%D~'!t^'3!t^%W!t^$!u`$!t[2!sM%4!sM%X!u,&q!to<X!to&X!to8q!to5q!to1!tI55!tI%Y!tI&r!tI<Y!tI&Y!tI8r!tI5r!tI-!v8&!tI17!tI%[!v;%!tF;\!tF&\!tF7!so%8!+/{%!u:&s!tZ5s!tZ/!t-1]!t-&]!t-=9!&F,%!t-&t!t-5t!t-+!u`&!t-,_!t-&_!t-=<!t-%`!t-&u!t-5u!t-,!se5=!se%a!se&!-9Z4:!-9Z&!wM,!se-?!se%c!se$!sb4!sJ%@!sJ%d!sJ&!ss%!,oE&+01e!u[&e!u[$S:wf5!,oO-+01eO!#]>0!s6,:w!,[L-!sH$_!s;$!,oH&!zz,!st+f!st2!s6-!tV$f!tV&x!t%7x!t%1!v3%!t%+h!t%2i!t%2!,on$S:y!t%7y!t%2!so/j!so2j!so&z!so7z!so/!tp+!so%l!so2!,p+$S:{!so7{!so0!s]/n!s]&|!s]7|!s],!tL,_p+02!#\k$!sZ6!sE%!#cN$!sd-!%ce2!#KT$+020p+01o!tX&!y|$N!y|$22!{/&}Q1H!uf$fJp+01bf>!%y31:}O1S:~Q7`!s1$O2!%y0-:~O!#H90p!&h-%!#H9;p!#:[%!#H9/p+01E!%NH2p+01S!&Ek$!%c3~!%c3~!%c3f!#TI%:Q:VO3S;!&`80S;1Q8bO7S;2!#FK';2!$I9P!%x+,\O2S;3f1O2S;4Q!%wz,:Nf2O2S;5Q!%w\@+02R!%mk4!zr$!#CD$!sM$!yU%25!s=$O2O2!%cU~!%cU~12v!uZ02!uZ9!#4U$!}Z72!}_2!}Z&O!}Z%3!}Z%;6Q1ap+01mfKfm!}W4;6O1S;7Q7`!s1$O2!%m$-;7!}W6B!}WCR!}W7F!}W7T!}W~!}W~!}WR;1!%m:$;!&<I+;8!|tS;4!%m3';5Q!%wB@+02S!|V:R!yz+!%m0++02R!|V~!|V~!|V93!uZ9!$Q':oO!#VY&o!#v]>!sM/1kO2S;9!#=D'!#j`$!so05O2S;:!tA2!#\]%!sO0!%CE4!sE/4!%cU/j!u2220!sQ'2!'<y&!}c2D!}cCT!}c7H!}c7V!%ca@!%&O>67!%&=$yO!&Syf4Y!#:l%;Q!%_uN!#x':!%'?G;!&Qy';!'QmE!%'4,!%&@~!%&@/!#<u$4!#<u%=f0!yl$f6!$qw'5!sA&>O2S;?!z2%6l!$PU5!#xrE!%&P@28!#xo&p+02=!s8$!#iZ$!s2%!#xv8<f^f7!#xvz!|80!#uT4!|W1!#w9:!sL1!}o4!sE04!%_L?21O2Q:e!tS2!s;$d!tI91!t&+1!tI7!sE/!tI'!#xV822!sQ+2!v$7!sE/!#xV5!#=b&!#3[?V!#3[6J!#3[6X!#>@~!#>@[!|m6!%+]17!+sV4^O3S;@!%O#+!'-F$S;A!%,+&;B!sl&!s/b!tS5!tE,0Q9Y!%-#%!tB%C!sd'C!sd3!'f'/a!sY-D!sY'!s/O!s}6XQ3[!s}-E!sY'!s/P!u64!vdk!t:5!%T+50Q66!u9-F!sY'F!u#=!s/5!s\Y!s/5!w^X!tL6!s\e!%5%0!s$~!s$@!$}q8!$PO&!%{q7h!+zs%!%|,3!%C^$k!,n20O!#TAw!#@E$!%4[I!%XW'4UO3S;G!%3E/O7S;H!$+bY!tqF!$&N,!$R_?7!tc4I!$LTv4Y!$LT0;<O7S;!%\mw!uI%!wiJ!w[&X!uv-K!tcxc!tcU!%+f&!$dO[!t`F!y=Q!t`d!#}':a!#I=F9!%Wg,!so;b!soH!&sO,!$3V4O!&h6x!#RC$;=!#_I$!&gh$q!%pW$!sB'>!%q?$6Q5c!$f@%1>Q26f6!+{`$_!+SE&1\!#Es+!#JX$3!'9_$4!se%!#Ji$`!-/q%2S;M!sP,6!%>5$5!sP+5!&O^$;Nf6!sz17!sP09:f7!#F[/f6!'tC$_f9!s~&!%>`36!%>`$!sM+6C!sH%!&+V0!s+D!#L8C!%3R&2Wp+02R!%3W'p,!$6R$Tfxp+01Kp+01Lp+01MfO!#Kd&!$6`~!$6`~!$6`=!#I|0!#K54!sE/!#K5'!sk43!sL+3!sk7!sE/!$6Z;24!sL+4!$6Z4!#WS%S;O!#KW@XO3S;P!#KZ4LO3S;Q!#K]4ZO3S;R!#K`~!#K`jgQ!#F8$;!$w?%;S!#C-&!s/=!#Hz+!#L''!v?$TQ9X!&yz9!#K$-!%ti$!t=&U!sP4TQ9Z!sl1;U!#Da:!#CI@!%0$7!$f6%4Q3kO4!%0A3!%0^$h!s>%!#CNL!#A}D!#@bD!#?qD!#>VD!#:2:C!#]:GG!#<J4!$mr$!#:+]!#9~4!#9#,\!,V{&6Q8qf!#e7'!#:9$5c!#:9&>!&{>$4O2Q;?O2Q;MQ!&{6,;NO2O2f9!#7k]!#7e+Yp+02T!#7a,UfVfz!#7W&:!ug$!%DF~!%DF~!%DF9!#5x/!#6F%!%DC&+02:!#j4%!/Fr$p+025fJf0Q!#614!#5w$!#5e$!#5S$!x`&!%DJ~!%DJ4;!#DQ+S;V!#pA+V!%DJZ;!zW&!%Wr+!$eY$!#pO7+02<p+02Afb!%DZ~!%DZTi2}5SEPW!'Qw$}i2~!s5$!'R4$~i303WL4pB0130i313WL3!s3$!'lz$2!sz-12!s/&!t@%i323WL2!sS$2!sSE33WL1!sS$3!sS?2!sS$43NE!t$%4i353NE!s`%5!s`'1!t5<62WB!sR$6!taE73WNI!sS$7!sSE82W!sR%8!sRC!s+$!v]&i391x!sQ1139!w|F!sF$xf=f0f8!$sF9sf<!$r3&!s;/=!s;$!$rF/sf>!$r++s!$qg2!%+8-!%H4Hs!$@?$!%9n-!%H4+s!%H4;!%,k/!#v/<!sM/!$af5!sl0!#k8,:;Q:<!#D;&G!tJ3MO2Q9<O2!$~ZO!$lB~!$lB@:!%YB&S;!$l+~!$l+A!#OS$!$l+jU!$l+1U!$l+$U!$l+<Q!$l+{!$ua/!yz5!%4b/!yz/=Q:G!s3+PQ:Q!|v%:XQ!$s_4!$sP$!$sA$:U!$hD~!$hDw!%Az~!{H/!$Ww-!%?^~!{3%S;X!$e%U;:Q;9!zx,o!zx%o!#U;&Op+01S!$dg~!$dg~!$dg5:Y!{G$ZQ:[!{G&fQ!$q:4!$q'$!$pt$:_!$b;b!yd=!#5Y/!$bWl;X!$bWUY!$bW1YO2S;Y!s0$p,!$bW&o!$bWY:g!w+U!$b;m;!$b;y!#9=&!$b;MY!$b;$!vx&!%7G~!%7Ga?f0f:!#C#/4D!#B]&n!'/p$!sw30!sw1!sFC1!#D\J!sFcxi3:3H!&~;$3:!#H9'!t]'!#Fd6w!#G26!#F_-Q1IQ8{O1ei3;5SEPFGpB213;i3<5SEPS!s5%<i3=!s5$F!s5$=O4i3>4LOCa!s6$!#5h$Si3?2G!|g$3?i3@2F!s2%@i3A5F1IN'!s5$AQ1!/C'/q!#?E$fo!+RSUtQ1_ft!z~%!''J/o!/C'$ei3B3S!#MT%Bi3C3S!#MT%C!v7+!'5i&!v]1Si3D3S!#MT%D!vd2!sS6E3S!#MT%E!sS?!vE%F3G!tb&Fi3G3G!tb&G!tbEH3G!tb&H!tbEI3G!tb&I!tbEJ3F!tb&Ji3K3F!tb&K!tbEL3F!tb&L!tbEM3F!tb&M!tbEN3WIN!sS$Ni3O3S!#Os%O!t5EP3S!s`&P!sSEQ3F!t$&Q!sSER3F!t$&R!sSES3SU!#RL$S!sS=i3T2a!uj$3Ti3U2KP!sX$U!sk${i3V2AH!s8$V!s8$bi3W1m!s7$Wi3X2L!t/%Xi3Y2st!s2$Yi3Z3RNG!s3$Z!s\$|o").
Qed.

(* [comment removed for export] *)
Lemma inf_objs_wclr : forall W RNG st LB cx m m',
  AHEAP AI L RNG st LB m ->
  inf_objs AI RNG LB cx Fu Zs payload m -> munch W m m' -> wmono bsegs m m' -> Forall wclr W ->
  inf_objs AI RNG LB cx Fu Zs payload m'.
Proof.
  intros W RNG st LB cx m m' AH IO MU WM FW. unfold inf_objs in *.
  destruct IO as (SHM & (SS1 & SS2 & SS3 & SS4) & PB & WB & NL & EOB & OSZ & OBCL & SHOB & R1 & R2 & D1 & NR & D16 & PF & PL & UNP & R3 & R4 & TSH & REST).
  pose proof SHM as (FIN & EZ & F256 & FBK). pose proof (ablk_lin _ _ FBK) as (FL1 & FL2 & FL3 & FL4). unfold AIMG_HI in FL1.
  assert (KZ : KLS <= Z.shiftr Zs 3 + 2147450880 /\ Z.shiftr Zs 3 + 2147450880 + 14 <= 0x10007fff8000).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold KLS. Z.div_mod_to_equations. lia. }
  split; [exact SHM|]. split.
  { split; [eapply shadow_bytes_munch_wclr; [exact SS1| exact MU| exact FW| lia| lia]|]. split; [exact SS2|].
    split; [eapply wr_at_transport; [exact SS3| exact WM]| exact SS4]. }
  split; [exact PB|]. split; [exact WB|]. split; [exact NL|]. split; [exact EOB|]. split; [exact OSZ|]. split; [exact OBCL|].
  split. { rewrite EOB in *. unfold A_OUTBUF in *. assert (E8 : Z.shiftr 6341120 3 = 792640) by reflexivity. rewrite E8 in *.
          eapply shadow_bytes_munch_wclr; [exact SHOB| exact MU| exact FW| unfold KLS; lia| lia]. }
  split; [exact R1|]. split; [exact R2|]. split; [exact D1|]. split; [exact NR|]. split; [exact D16|]. split; [exact PF|]. split; [exact PL|].
  split.
  { eapply unpoisoned_munch_wclr; [exact UNP| exact MU| exact FW|].
    destruct PB as (ps' & _ & [(pd & PDI & _)|(N0 & DE)]).
    - pose proof (AI_block_bounds AI _ _ _ _ _ _ AH PDI) as (_ & _ & X). cbn [ab_addr ab_size] in X. atop_facts. unfold KEND. lia.
    - unfold KEND. lia. }
  split; [exact R3|]. split; [exact R4|].
  split; [| exact REST]. unfold u2_tabsh in *. destruct TSH as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10).
  split; [eapply shadow_bytes_munch_wclr; [exact T1| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T2| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T3| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T4| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T5| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T6| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T7| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T8| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T9| exact MU| exact FW| unfold KLS; lia| lia]|].
  eapply shadow_bytes_munch_wclr; [exact T10| exact MU| exact FW| unfold KLS; lia| lia].
Qed.

(* [comment removed for export] *)
Lemma uc_emem_strm : forall Wd RNG st' LB st v m m',
  AHEAP AI L RNG st' LB m -> uc_shape Wd LB ->
  inf_objs AI RNG LB (ucx Wd st) Fu Zs payload m ->
  uc_emem Wd st v m -> munch [(Zs, Zs + 112)] m m' -> wmono bsegs m m' ->
  rw_cells bsegs m' Zs (strm_cells (Z_to_bv 64 (D + t_cin st)) (Z_to_bv 64 (n - t_cin st)) (v_zti v) (Z_to_bv 64 (OB + t_cout st))
                                   (Z_to_bv 64 (262144 - t_cout st)) (v_zto v) (v_zmsg v) (Z_to_bv 64 S) (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE)
                                   (v_zopq v) (v_zdt v) (v_zadl v) (v_zres v) (v_zp1 v) (v_zp2 v) (v_zp3 v)) ->
  uc_emem Wd st v m'.
Proof.
  intros Wd RNG st' LB st v m m' AH SH IO EM MU WM STRM.
  destruct (uc_shape_facts Wd RNG st' LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). pose proof (ablk_lin _ _ SBK) as (SL1 & SL2 & SL3 & SL4). unfold AIMG_HI in *.
  assert (SEPSF : S + 7176 <= Fu \/ Fu + 256 <= S).
  { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB ps S 7176) (FB2 Fu) AH SIN FIN ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
  unfold inf_objs in IO. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in IO.
  destruct IO as (_ & _ & (ps' & _ & PD) & _ & _ & _ & _ & _ & _ & _ & _ & D1 & NR & _ & _ & PL & _).
  assert (SEPD : D + n <= Fu \/ Fu + 256 <= D).
  { destruct PD as [(pd & PDI & _)|(N0 & DE)].
    - pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB pd D n) (FB2 Fu) AH PDI FIN ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia.
    - left. lia. }
  unfold uc_emem, inf_emem in *. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in *.
  destruct EM as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & (obr & E10) & E11 & BKE).
  split; [exact STRM|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM|]; rewrite istate_cells_size; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply f16arr_transport; [exact E3| exact MU| exact WM|]; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply f16arr_transport; [exact E4| exact MU| exact WM|]; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply f32arr_transport; [exact E5| exact MU| exact WM|]; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply rw_cells_transport; [exact E6| exact MU| exact WM|]; cbn [disjoint_from cells_size csize itail_cells Nat.add]; split; [lia| exact I]|].
  split; [eapply f8arr_transport; [exact E7| exact MU| exact WM|]; unfold A_OUTBUF; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply bytes_at_transport; [exact E8| exact MU|]; rewrite length_map; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [exact E9|].
  split; [exists obr; eapply rw_cells_transport; [exact E10| exact MU| exact WM|]; unfold A_OUTBUF; cbn [disjoint_from cells_size csize Nat.add]; split; [lia| exact I]|].
  split; [| exact BKE].
  intros WNZ. destruct (E11 WNZ) as (fw & FWA). exists fw.
  destruct WIN as [W0|(pw & WI & _ & WB & NE1 & _)]; [exfalso; exact (WNZ W0)|].
  pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB pw Wd 32768) (FB2 Fu) AH WI FIN NE1) as X. cbn [ab_addr ab_size] in X.
  eapply f8arr_transport; [exact FWA| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

Hypothesis S0SP : bv_unsigned s0 <= SP.   (* 1.4: uncompress hands its s0 = destLen (a fake-frame address) through *)

Lemma not_in_ranges_hd : forall lo' hi' W a, ~ in_ranges ((lo', hi') :: W) a -> ~ (lo' <= a < hi').
Proof. intros lo' hi' W a H X. apply H. exists (lo', hi'). split; [left; reflexivity| exact X]. Qed.

(* [comment removed for export] *)
Lemma uc_inv_strm : forall Wd RNG s LB st v m m',
  uc_inv Wd RNG s LB st v m -> munch [(Fu + 32, Fu + 144)] m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  rw_cells bsegs m' Zs (strm_cells (Z_to_bv 64 (D + t_cin st)) (Z_to_bv 64 (n - t_cin st)) (v_zti v) (Z_to_bv 64 (OB + t_cout st))
                                   (Z_to_bv 64 (262144 - t_cout st)) (v_zto v) (v_zmsg v) (Z_to_bv 64 S) (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE)
                                   (v_zopq v) (v_zdt v) (v_zadl v) (v_zres v) (v_zp1 v) (v_zp2 v) (v_zp3 v)) ->
  uc_inv Wd RNG s LB st v m'.
Proof.
  intros Wd RNG s LB st v m m' (AH & IO & AV & MD & EM & ST & MI & FR & PFA & OK & RS & FP & SH) MU WM MI' STRM.
  destruct (uc_shape_facts Wd RNG _ LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). unfold AIMG_HI in FL1.
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  assert (MU' : munch [(Zs, Zs + 112)] m m') by (replace (Zs + 112) with (Fu + 144) by lia; exact MU).
  pose proof (magree_of_munch bsegs _ m m' MU WM) as AG.
  unfold uc_inv.
  split; [eapply (AI_frame AI _ _ _ _ m m' _ AH MU WM); constructor; [cbn [fst snd]; eapply (acr_fake AI _ 2 Fu 256); [exact FIN| lia| lia]| constructor]|].
  split; [eapply inf_objs_wclr; [exact AH| exact IO| exact MU| exact WM|]; constructor; [eapply wclr_ablk; [exact FUB| lia| lia]| constructor]|].
  split; [exact AV|]. split; [exact MD|].
  split; [eapply uc_emem_strm; [exact AH| exact SH| exact IO| exact EM| exact MU'| exact WM| exact STRM]|].
  split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [exact MI'|].
  split.
  { eapply (uc_frame_agree ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL SPAB ltac:(lia) TOP S0SP); [| exact FR].
    eapply magree_mono; [exact AG|]. intros a KP. cbn [outside]. split; [| exact I].
    destruct (uc_keep_step Wd RNG _ LB m a AH SH KP) as [_ NW]. pose proof (not_in_ranges_hd _ _ _ _ NW). lia. }
  split.
  { eapply magree_trans; [exact PFA|]. eapply magree_mono; [exact AG|]. intros a PA. cbn [outside]. split; [| exact I].
    destruct (uc_pf_step Wd RNG _ LB m a AH SH PA) as [_ NW]. pose proof (not_in_ranges_hd _ _ _ _ NW). lia. }
  split; [exact OK|]. split; [exact RS|]. split; [exact FP| exact SH].
Qed.

(* [comment removed for export] *)
Lemma uc_inv_ret : forall Wd0 Wd RNG RNG' s s' LB LB' st v m st' v' m',
  uc_inv Wd0 RNG s LB st v m -> fp_le RNG RNG' -> aps_rest s' = aps_rest s -> uc_shape Wd LB' ->
  mem_inv bsegs m' -> stk bsegs m' lo SPA ->
  AHEAP AI L RNG' (aps_m s') LB' m' ->
  client_agree AI LB' SPA (inf_WR (ucx Wd st) (ILAY SPA 0 Zs 0 lo)) m m' ->
  inf_objs AI RNG' LB' (ucx Wd st) Fu Zs payload m' ->
  ainv (ucx Wd st) st' (v_lf v') (v_cf v') -> t_mode st' <> MEM ->
  inf_emem (ucx Wd st) Zs st' (v_lf v') (v_cf v') (v_wf v') (v_fo v') payload (v_zti v') (v_zto v') (v_zmsg v') (v_zopq v') (v_zdt v') (v_zadl v') (v_zres v')
           (v_zp1 v') (v_zp2 v') (v_zp3 v') (v_havedict v') (v_dmax v') (v_check v') (v_total v') (v_back v') (v_was v') (v_pad v') m' ->
  uc_inv Wd RNG' s' LB' st' v' m'.
Proof.
  intros Wd0 Wd RNG RNG' s s' LB LB' st v m st' v' m' (AH & IO & AV & MD & EM & ST & MI & FR & PFA & OK & RS & FP & SH)
         FPL RS' SH' MI' ST' AH' CA IO' AV' MD' EM'.
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  unfold client_agree in CA.
  unfold uc_inv.
  split; [exact AH'|]. split; [exact IO'|].
  split; [exact (ainv_rebase _ _ _ _ (8 * (n - t_cin st') + t_bits st' + (262144 - t_cout st')) (fun _ => 0) AV')|].
  split; [exact MD'|]. split; [exact EM'|]. split; [exact ST'|]. split; [exact MI'|].
  split.
  { eapply (uc_frame_agree ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL SPAB ltac:(lia) TOP S0SP); [| exact FR].
    eapply magree_mono; [exact CA|]. intros a KP. exact (uc_keep_step Wd RNG' _ LB' m' a AH' SH' KP). }
  split.
  { eapply magree_trans; [exact PFA|]. eapply magree_mono; [exact CA|]. intros a PA. exact (uc_pf_step Wd RNG' _ LB' m' a AH' SH' PA). }
  split; [eapply aps_ok_rest; [exact RS'| exact OK]|]. split; [rewrite RS'; exact RS|].
  split; [eapply fp_le_trans; [exact FP| exact FPL]| exact SH'].
Qed.

(* [comment removed for export] *)
Lemma uc_link : forall m k prev,
  uc_frame ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL j8 j16 n0 trc m ->
  prev < SP -> SP < al_top L - 16 -> SP mod 8 = 0 -> (3 <= k)%nat ->
  4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  uchain m (al_top L) AMALLOC_PC prev SP k (bv_unsigned ra :: trc).
Proof.
  intros m k prev (_ & FRB & _ & _ & _ & _ & _ & _ & _ & _ & UC) PV TP S8 K3 RA4 RANE.
  unfold UFRB in FRB. rw_split FRB 11%nat FRx FRsr. clear FRx.
  destruct FRsr as [[_ BSR] _]. cbn [cells_bytes cbytes app] in BSR. rewrite app_nil_r in BSR.
  apply bytes_at_app in BSR. destruct BSR as [BS0 BRA]. rewrite length_le8 in BRA.
  replace (SP + -16 + Z.of_nat 8) with (SP - 8) in BRA by lia.
  replace (SP + -16) with (SP - 16) in BS0 by lia.
  pose proof (bv_unsigned_in_range 64 ra) as RRA. pose proof (bv_unsigned_in_range 64 s0) as RS0. unfold bv_modulus in *. cbn in RRA, RS0.
  replace (bv_unsigned ra :: trc) with ((if bv_unsigned ra =? AMALLOC_PC then [] else [bv_unsigned ra]) ++ trc)
    by (replace (bv_unsigned ra =? AMALLOC_PC) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
  eapply (uc_step m (al_top L) AMALLOC_PC prev SP k (bv_unsigned s0) (bv_unsigned ra) trc); try lia.
  - rewrite Z_to_bv_bv_unsigned. exact BS0.
  - rewrite Z_to_bv_bv_unsigned. exact BRA.
  - replace (bv_unsigned ra =? AMALLOC_PC) with false by (symmetry; apply Z.eqb_neq; lia). apply UC. lia.
Qed.
End Inv.
End AI.
End CANSEC1.
