(* reloc-zl14c a3a19101d432b550ccbf41eb83b02018 *)
(* reloc-zl14c 5d58269494d145346790f3a06d50ab52 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP Bytes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad STree AsanCtrl AsanEmbed AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg RtCells AProto ABase ABytes AMalloc_iface AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.U2A Require Import U2AShadow U2AArr U2cA_glue.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.U3A Require Import U2AObj U2AClient U2AIface U2AGlue U2AIfaceS InfABase InfAIface U2cA_pre.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U2cA_inv () := KReplay.lz_vm "##v,I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4LibA5ExecF9footprintI!t5uSpec8AsanCtrl6astate00!ud,4Init9Datatypes4list00I:!tWtUnpW5AsanW5ABase6ablock00I45stdpp9bitvector;definitions2bv00K!wc=N02!sD=8positive!sKI3!v5<6option00C!v7~W=AM!sE%iface5AHEAPC=!t?x3U3A8U2cA_inv7CANSEC12AI3Inv8uc_shapeC<!tJ~!tJ57uc_keep!ui~!ui;>!ui'_facts!xv25Logic3and00C46Stdlib5Lists4List2InK!|?~!|?21!t:~!t:-kind!|E?1Z02C!vF8not!tq~!tq31!~8G1!x@82or!#5a3!s@&eq!#3|?Z!sx;ex!#8{w!#7l/4aptrC!w$~!w$&4ablkC5!{V&6ZArith6BinInt1Z3add!#5d~!#5d1<aclient_addr!tF~!tF33aci!w2~!w2'9in_rangesK!#=1@2!#=Q<prod!zt/!sF81!uCz3U3A6U2AObj8A_OUTBUF!uAB1!vv~!vv'8ablk_lin!{-<2le!tV~!tV'7AIMG_HI!~zu3Lib8RunConst4ATOP!}i=pow!sC<7div_mod!sd=mul!sC=div!sC<6modulo!sF<=mod_pos_boun!tO=2lt!siAneg!si25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!wxt6Common7RunDraw:atop!~[%!uU<>pow!v@$nonneg!#9r74True00!sj<:pow!sf+!sJ&9micr!ut$:ZM!s1';!s_%!ub$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#><>1Z!t_M2!#4Y;3nat!sEC1!vBN2!sRN!s~76VarMap1t!uS8!sD,2!sD@1I!sD?!xb75Tauto8GFormula08I!vyC7!sQ'!#GZ+!su35eKind!#:p<uni!t\?4!#D/&!t|D7!sJF4K!uHL1!zU>5PExpr!sI8!st13Op2!z~/!us8!sF=!#QI&2!tZE!sIF3!sIE5!uHI5!w1F!sqJ3!yO<8B!sq&!sH6!|\-CZ!sT$Checker_soundK!#If:1!zF=bool!#B8>!sF$1!tZA=!tZ0!sR6!}6&4f!{y5!ts%5Fals!#80>6shiftrC!#YG?;bv_unsigned!#A/~!#A/%3KLS!w99or!vQ89SatDivModCZ_mod!#:Q%!s,&!zeE7!t<<2!zXF6!sJF3!#RU78eq_ind_r!{BD!#9j%5!sOK7!x_<?!x_%_div_pow!~FF4!#CH<sub!vY83and!#Hz~!#Hz+in_block!#H^~!#H^&in_fake!#TZy9AsanEmbed4sha!#3z:x!vu~!vu,7ab!#S;~!#S;$!t9,siz!vt~!vt&6ASHOFF!}?86eq_sym!#Uz~!#Uz1;shad_unshad!#Se}7U2AGlue5shadE!uV~!uV3BAI!}O%s_disjoint!w@<indI!#a3~!#a300!|h8!#Lx$1!tr89False_ind!#T9x9LiaTuning9zify_done!#sb<!#c$+0C!#?D:3fst!sC=sn!#=\~!#=\&?ablk_clear_band".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Section AI.
Variable AI : AMallocIface.
Notation CI := (aci AI).
Notation FB1 F := (mkABlock (ABFake 1) F 128).   (* [comment removed for export] *)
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
  - eapply rw_cells_recast; [apply (rw_cells_image0 asegs m 0xd01d0 (le8 (Z_to_bv 64 887168)));
      [ intros a Ha; rewrite <- (Z_to_bv_bv_unsigned a); apply R; rewrite length_le8 in Ha; unfold ARELRO_LO, ARELRO_HI; lia
      | vm_compute; reflexivity | lia | rewrite length_le8; lia ]
      | cbn; split; exact I | reflexivity | reflexivity].
  - (* 1.4: the second conjunct is True (no GOT words for zcalloc / zcfree, U2AIface) *) exact I.
Qed.

Lemma shadow_bytes_magree : forall P m m' s1 s2 f,
  magree asegs P m m' -> shadow_bytes m s1 s2 f -> (forall a, s1 <= a < s2 -> P a) -> shadow_bytes m' s1 s2 f.
Proof.
  intros P m m' s1 s2 f HP SB HR. pose proof SB as (A & B & _). eapply shadow_bytes_agree; [exact SB|].
  intros s Hs. destruct (HP s ltac:(lia) (HR s Hs)) as [E _]. exact E.
Qed.

(* rt-model-equiv 2026-11-11 (1.4): a chain whose frame is not above prev stops at once, in every memory. *)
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
Definition uc_frame (j8 j16 : list byte) (n0 dl : Z) (trc : list Z) (m : amem) : Prop :=
     rw_cells asegs m SPA (UFRA sp Fu j8 j16)
  /\ rw_cells asegs m (SP + -104) (UFRB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
  /\ stk asegs m (SPA + 56) (SP + -104)
  /\ rw_cells asegs m Fu UFHD /\ rw_cells asegs m (Fu + 248) [C8 (Z_to_bv 64 FLG)]
  /\ rw_cells asegs m SHF UFSH
  /\ rw_cells asegs m DL [C8 (Z_to_bv 64 dl)] /\ rw_cells asegs m SL [C8 (Z_to_bv 64 n0)]
  /\ shadow_bytes m (Z.shiftr DL 3 + 2147450880) (Z.shiftr DL 3 + 2147450880 + 1) (fun _ => 0)
  /\ shadow_bytes m (Z.shiftr SL 3 + 2147450880) (Z.shiftr SL 3 + 2147450880 + 1) (fun _ => 0)
  /\ (forall k, (2 <= k)%nat -> uchain m (al_top L) AMALLOC_PC SP (bv_unsigned s0) k trc).

Hypothesis SPAB : SP - 176 <= SPA <= SP - 160.
Hypothesis SPT : SP <= 2^47.
Hypothesis TOP : al_top L <= 2^47.
Hypothesis S0SP : bv_unsigned s0 <= SP.   (* 1.4: uncompress hands its s0 = destLen (a fake-frame address) through *)

Lemma uc_frame_agree : forall j8 j16 n0 dl trc m m',
  magree asegs uc_keep m m' -> uc_frame j8 j16 n0 dl trc m -> uc_frame j8 j16 n0 dl trc m'.
Proof using SPAB SPT TOP S0SP.
  intros j8 j16 n0 dl trc m m' AG (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11). unfold uc_frame.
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
Variables (S D n dl : Z) (payload : list Z) (ps : AsanCtrl.aptr) (LB0 : list ablock).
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
  icx_of S D n OB dl Wd (t_cin st) (t_cout st) (8 * (n - t_cin st) + t_bits st + (dl - t_cout st)).
Definition umu (st : ist) : Z := (8 * (n - t_cin st) + t_bits st + (dl - t_cout st)) * 134217728 + (n - t_cin st).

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
  /\ stk asegs m lo SPA /\ mem_inv asegs m
  /\ uc_frame ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL j8 j16 n0 dl trc m
  /\ magree asegs uc_PF m0 m
  /\ aps_ok L s /\ aps_rest s = aps_rest sR /\ fp_le RNG0 RNG
  /\ uc_shape Wd LB.

Hypothesis LOC : ATOP + 4096 <= lo.
Hypothesis LOSPA : lo <= SPA.
Hypothesis SPAB : SP - 176 <= SPA <= SP - 160.
Hypothesis SPT : SP + 48 <= 2^47.   (* [comment removed for export] *)
Hypothesis FU256 : Fu mod 256 = 0.
Hypothesis FUB : ablk Fu (Fu + 256).
Hypothesis F1128 : F1 mod 128 = 0.
Hypothesis F1B : ablk F1 (F1 + 128).
Hypothesis F1IN : In (FB1 F1) LB0.
Hypothesis LBH : forall b, In b LB0 -> ablk (ab_addr b) (ab_addr b + ab_size b).
Hypothesis SBK : ablk S (S + 7176).
Hypothesis OBC : exists iv, In iv CI /\ fst iv <= OB /\ OB + 262144 <= snd iv.
Hypothesis DLR : 0 <= dl <= 262144.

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
  aclient_addr CI LB SPA a /\ ~ in_ranges [(Zs, Zs + 112); (S, S + 7176); (OB, OB + dl); (Wd, Wd + 32768); (0, 32768)] a.
Proof.
  intros Wd RNG st LB m a AH SH [HC HN].
  destruct (uc_shape_facts Wd RNG st LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  assert (TSP : ATOP <= SP) by lia.
  split; [eapply aclient_addr_weaken; [exact SUB| | exact HC]; lia|].
  intros (iv & Hiv & Hr). cbn [In] in Hiv. destruct Hiv as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [fst snd] in Hr.
  5: { apply HN. exists (0, 32768). split; [right; right; right; left; reflexivity| exact Hr]. }
  - apply (client_outside_blk L RNG st LB LB0 m (FB2 Fu) SP a AH FIN FNI SUB FUB TSP HC). cbn [ab_addr ab_size]. lia.
  - apply (client_outside_blk L RNG st LB LB0 m (HB ps S 7176) SP a AH SIN SNI SUB SBK TSP HC). cbn [ab_addr ab_size]. lia.
  - apply HN. exists (OB, OB + 262144). split; [left; reflexivity| cbn [fst snd]; lia].
  - destruct WIN as [->|(pw & WI & WNI & WB & _)].
    + apply HN. exists (0, 32768). split; [right; right; right; left; reflexivity| exact Hr].
    + apply (client_outside_blk L RNG st LB LB0 m (HB pw Wd 32768) SP a AH WI WNI SUB WB TSP HC). cbn [ab_addr ab_size]. lia.
Qed.

(* [comment removed for export] *)
Lemma uc_keep_step : forall Wd RNG st LB m a,
  AHEAP AI L RNG st LB m -> uc_shape Wd LB -> uc_keep sp SPA Fu SL a ->
  aclient_addr CI LB SPA a /\ ~ in_ranges [(Zs, Zs + 112); (S, S + 7176); (OB, OB + dl); (Wd, Wd + 32768); (0, 32768)] a.
Proof.
  ltac2:(KReplay.run1z (kr_t_U2cA_inv ()) [] "#0@Qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000Ng0025g003^S11g004>S12O1g005jS13g006MS14g006kS15Q!s%1g007PS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<!sw$85Q13Q14Q18O1O1O1pB1000Q!tX$8Wp,2rcp,2AIp,1Lf4f3f2f1O7g00:HS1=f6f3O2g00<Dp,2spp,3SPAp,2Fup,2SLf2O5g00>;f8f7f6f5f4!sg+@=S1>Q12g00@XS1?Q12f0p,3LB0O3S1@Q!s9%1f7O3!td%i201bpB1120Q1>!sF%g00@oS1Ag00B[S1Bg00DGS1C!v&$!uz&DO1S1E!td$Q!s@&5Q!u|%FO1S1GO1S1HO3S1If5O3Q1>g00DeS1J!t2%Q1I!tf'O1S1K!tK+Q!tF$E>S1Lp,2psO1p,1S!t2-5g00FjS1MQ!wm4Q1M!s%$!tr&NO1S1O!wJ%S1P!s/%!s$'S1QO3S1R!tl&Q!tg,R!tg/Sg00GOS1Tg00GiS1UQ10f8g00HCS1VO3S1Wg00HaS1Xg00I;S1YQ1Y!uD/Q1Lf0O1f9!u:/!s%1G!tc,ZO1S1[!s2%\O1S1]O3S1^f6!tt3^!tt,!v{%J`S1_!ys$f9g00LHS1`f9Q1]O2!sb,U!sb%Q1I!s_%!s9/AQ1B!tr$!v]$p,2F1!s5$!x>$aO3S1bO3O1O2!s$%i212pwpB012!s:+!s$%!t;$2Q!z,-8!z,'!z$2Q1I!uP+!xq/R!s<+SQ1T!tr$0f9Q1VO3Q1XQ!w&<:Q!vN%cf7!vN3c!vN0Q!vI':Q1`!s]%2S1d!vG3c!vG5cQ!u}1!uw5!wU%LeS1e!t2$g00N]!~T,O2S1ff7!~5%f5O5Q1Jg00PLS1gg00R9S1hg00RYQ10Q10O2S1ig00S9S1j!s9%Q1`!}/,:O1S1kO2S1lQ1`Q1l!s<$PO1S1mO2O4S1nQ1hQ1iQ!se'!|^%`!s,%QO2S1oO4S1p!sM2g00SYS1q!s|$qp,2dl!sv%r!sO2f:Q1dO4!s<2Q1VQ1]O4S1sg00UDS1tQ1iO1O3S1uO3!s$%f5O2O1O2f0!yG2:!yG>9!yG89!yG5<!yGE=!yG&vf:!yG3v!yG9=Q1`!s]%!|e4v!yD5v!yDG!uQ,:!uQ8:!uQ5=!uQE>!uQ&wf;!uQ3w!uQ9>Q1`!s]%2S1x!uT3w!uT5w!uTB!sg$!{k%Q1ff;!{Z&9!{Z$Q1g!yI'!z`+!zB+!yz4>Q1xO4Q!yQ-9!yQ,!v]'<!v]8=!v]5@!v]EA!v]&yf>!v]3y!v]9AQ1`!s]%!y04y!vZ5y!vZG!u?1>!u?5A!u?EB!u?&zf?!u?3z!u?9BQ1`!s]%2S1{!uB3z!uB5z!uB@!xt2?!xt&=!xtVBQ1{!xt1=!xt,!vK1A!vK5D!vKEE!vK&|fB!vK3|!vK9EQ1`!s]%!xd4|!vH5|!vHE!u7'B!u75E!u7EF!u7&}fC!u73}!u79FQ1`!s]%2S1~!u:3}!u:5}!u:>!xZ2C!xZ&A!xZVFQ1~!xZ1A!~P3RfD!vC5H!vCEI!vC%20fF!vC220!vC9IQ1`!s]%!xT320!v@420!v@C!t}-I!t}EJ!t}&1fG!t}31!t}9JQ1`!s]%2S2!u$41!u$51!u$<!x@2G!x@&E!x@VJQ22!x@1E!x@,!v1-L!v1EM!v1&3fJ!v133!v19MQ1`!s]%!v-43!v-53!v-<g00UdS24!#CW&Fu!#Bm+HO2S25p,3FUBO4!#D6$WPS26g00WlS27!sN$O2S28Q1>Q26Q1V!s9+9!s9&25g00YWS2:!t1$O1O2S2;!sS$`Q25Q1CQ18O1S2<!t[$[;S2=Q1D!s>$M!s%-!#Nj'2>O1S2?!s2%@O1S2AO2S2BO2S2CO2S2DO2S2E!xY%28Q2E!xb2L!xb&J!xbVOQ1`fO!w=%!xi0J!xi+!tA+29Q2D!tJ2P!tJ&N!tJVSQ1`fS!tJ6N!tJ,!tA'2;Q2C!tJ2T!tJ&R!tJVWQ1`fW!tJ6R!tJ,!tA$!y`-1!y`&1Q1aO2S2Fp,3F1!y`%!y0$!yV$!x~$G!yV0!s9$H!sL'FQ!yQ0I!yQ'FQ2<O2Q!xg%JO2S2KO2S2L!xg&GQ2L!uw2Y!uw&W!uwV\Q1`f\!uw6W!uw,!tA'2HQ2K!tJ2]!tJ&[!tJV`Q1`f`!tJ6[!tJ,!tA'2IQ2J!tJ2a!tJ&_!tJVdQ1`fd!tJ6_!tJ,!tA$!xg+1SQ1op,3SBK!xY01SO2S2M!xX-!s8%N!s8'o!xW1O!xW&1o!xW/PO2S2QO2S2R!xW&MQ2R!ug2f!ug&d!ugViQ1`fi!ug6d!ug,!tA'2NQ2Q!tJ2j!tJ&h!tJVmQ1`fm!tJ6h!tJ,!tA'2OQ2P!tJ2n!tJ&l!tJVqQ1`fq!tJ6l!tJ,OQ2PfhQ1bp,4F1INO2!#:h&bfqO3g00[XS2S!#95$2<O2S2T!#9|&0Q2!#Qw$S2UO1S2V!s<%!#9i&g00\9S2WQ2<g00\VS2X!sm/YO2g00]3S2Z!s=/[O2!#S`&S2\g00]SS2]!sH/^g00^:S2_Q1V!s9&`!zA+Q2[O2S2aQ2_Q2[!sE$O2!su'bg00^VS2c!su/d!sQ$!u?$2S2e!sp$!s7$2[O2!{P$[!sB$!sm,fg00_=S2g!sm/hQ2U!v4'Y!v4$!sU'ig00_cS2j!sU/k!sU-[!#<P$!sW+l!sh$0!tG$0Q!wC%!#6p&m!wC,1a!wC&nO1!w@,1Q1`Q2WQ1aQ!w6%!s`'oO2Q!w1%!s8'p!w1/qQ!w+%!sC'rQ!w#%1a!}K&!v|%pO2S2s!v@$p!sB$!v5,tQ2c!sh/u!sh$!ts$!sh%!s4$2p!vt&p!vt2vQ!vo%!se'wQ2n!v@'o!vo0xQ!vj%!sP'y!sP-p!s?$!sR,z!sc$0!t=$!vj'!#A>&{!vj-!#Hb$S2|!vj/u!vj'H!vj&!s`'}!vj+!s8'~!vj-30!vj&!sC&31!vj'H!vj0~O2S32!vj$~!sB$!v'+33!vj&!sh'4!sh$H!vj0H!sh$!vj$~!vj135!vj&!se'6Q2|!v@'}!vj/37!vj&!sP'8!sP-~p!zV039!sc$0!t=$0g00`IS3!#8,&!uM'!#gg:!s%SM!s%:!sA>!s%/NO1S3;!#jn0!#i9'3<!s1,=!sJ9!s$GS3>!#:}/3?!wR$!v0,!v&~!v&$MQ3<O1S3@!tzE!s$AS3AO2S3BO2S3Cg00b5Q1DQ2!s;$D!zz'D!z&%1V!s?$!s<&2B!z3'!y;'E!sK&1DO2S3Fg00b]S3Gg00c9!s|%f!}U$0000i222HapB0122S3HQ3FQ3G!t3'!t$/!sF$I!#:u$!s%-hg00c]S3Jg00dIS3Kg00e5S3L!z^%e^S3M!s1%fGS3N!s1&hS3O!#K@$2S3Pg00gFS3Q!sC%goS3RQ!s%-g00hNS3S!vE%TO1S3UO1S3VO1S3WO2S3XO3Q!t@$Q!sk$Q3UO2S3Y!s:1TO2S3ZQ!t]$Q3P!s='RQ!t$$2S3[O3S3\!#=6$Q3K!sd1RQ3WO1S3]O2S3^!sB'!sr+Y!tP,ZQ!sp%_O3O3g00hmS3`!sC'[!sv'SO2S3aO3S3bg00iYS3c!#UQ&tQ3JO1O3S3dQ11!s3$g00jES3e!sa$!s+3g00jcS3fQ10f5O2S3gf5g00kAS3hQ10O1O4S3if5Q!s5+f5!sf'!s8%f5Q!se%4O2S3jO4S3kO4S3lf1!sO5!s6%!sU$3O2S3mf2!t$,S3nO4O4g00k_S3o!s<$g00l=S3pg00laS3q!s;'mLS3rg00mkS3sQ3sg00nKS3tQ3pQ!sL&Q3rQ!sB$Q3tg00nkS3u!sB:oOS3v!sB9103S3w!vH$10^S3xQ10!#6j%yg011AS3zQ!s<&VO2S3{O4g011hS3|O7O6g012HS3}Q3sO1Q!t49Q!t/'2jS3~Q10Q2?O2S40Q3zg013MS41!sG%40S42!vb$yQ!sP%19O2S4!z4$!s6%NO2S44O3O4Q!tP$8Q!tK+!v98!s=<!ty>Q3{g014SS45!ur&2<O2S46!tC&S47!tD'g015:S48!t2Z5^S49!uQ'6O2S4:!t2&!scA4:Q45Q!t_+O7O8S4;!v%[u!u4U46Q3zQ3{!tO'6S4<Q!xuGQ!xe$Q!x`$Q!x[%46!ux'OO2S4=O3Q4:!xPO!t=@4!tw0!trJ:!s[0S4>O8!s$%g016E!s`,tO2S4?g016gf0f2g017Yg0183S4@g018SS4AO2Q1UQ!s6$93f0f2O2Q4AO3dg019_!un$Vf1O3O4S4Bi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#_S$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:Q!#:X12|g01:>S4C!#;%$!#b5%3!#EF'f5O2f2!#E&+Q!#LQ,!uV$2_f2!#LL/Q2UQ!su'S4D!sx&5!sx&2<f6O2f3!sx-!sG%4!#Fv$4EQ4E!#=_-!so'F!#<r,6!s+$7!s+$8!s+$9!s+$:f0f5fCp,2Fuf4fBf:fGfHp,5FU256O9i2;7__arith!vs$;i2<9__sat!si%212<i2=!s9'30!s9$=i2>3H14!s3$>i2?2r1!s2$?i2@2q!s2%@i2A3H13!s3$Ai2B3H12!s3$Bi2C3H1!sM%Ci2D3H1!t#%Di2E2H!tF%Ei2F2r!s>%Fi2G2q!s2%Gi2H2H8!s2$Hi2I2H7!s2$Ii2J2H6!s2$Ji2K2H5!s2$Ki2L2H!tz%Li2M1r!s1$Mi2N1q!s1$Ni2O2H!tw%Oi2P2H!tv%Pi2Q2H!tu%Qi2R2H!tP%Ri2S1H!s1$S!#P7'!#hE$!#Ox&!#62$GQ!#T#-!#Oe&2<!#Oe'!sM%H!#Oe,!s8%I!#Ky,4J!#Oe'!sC%K!z0/Q4IO2S4LQ2_Q4I!#S[04M!#O]'!s`%NQ!#SK-4I!#De$4I!#Ki04O!#OU'!s]%P!#Ro+4H!#Ki-4Q!#OU'!sP%R!sP-Ip!#OU/4S!sc$0!t=$0Q2TQ2\Q2^Q2bQ2dQ2fQ2hQ2iQ2kQ!#Sk2mQ2qQ2rQ2tQ2uQ2vQ2wQ2xQ2yQ!#PQ2{Q30Q31Q33Q34Q35Q36Q37Q38Q!#M70Q!#M2+3CQ3DQ3EQ3HQ!#FE4!#BH+!#B=4!#@z%2O2S4Tf5Q3m!#Aw$!#B''1Q3lO4Q!#@|%!#:6~!#:6%!#@9%aO2S4U!#:A1!#8JH!#:%%!#LJ'!#lr$4VO1S4WO2S4X!#:^3U!s['M!$?Y$2S4Y!#@@+8O2S4Z!#:nM!#=_[!#<qKX!#<q;3;O2S4[!#<qpZ!#<q8!#<D+Q4?Q4BpB212!#41$!#4Y$!#:=$6!#:m$!#:e$!#:]$!#:U9nQ!#:P:a!#:P3!#91K<fJ!}|$f;fIfAfNfOp,5F1128O!#7K$;!s+$<!s+$=i2T3H1!s?%Ti2U2r!#6F$Ui2V2q!s2%Vi2W3H1!#7e$Wi2X3H1!#7f$Xi2Y3H1!#7g$Yi2Z3H1!#7h$Z!s+$>!s+$?!s+$@!s+$A!s+$!vY%C!s+$D!s+$E!s+$F!s+$G!s+$!#7S$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#87&!#6'$3!#3H01T!#76$!#g7%s!#>C$sQ2BO!~}$\!sH-2Fu!sG,1l!sG%]!sG+!$<M/!#Vh17O1S4^!#Ur,4_O2S4`!t?-5!sv%a!sv/g01:[S4b!s~,!~8,cO2S4d!#X^S!#W~DS4eO2S4f!ub-`Q4fQ1kO2S4g!#R0$!tr0;;Q1<p,2spO2S4h!tb$9O1S4iO2S4j!so1j!#9g%k!so0!$Ki$!sO-!s7$!sQ&l!sQ+!|,$!sn%bQ4jQ!u|%mQ!u%%nO3!sI1!sk%!sK%o!sK&pO3!#TE$!#TK&!xp1t!tQ%t!xp+q!sH$!xs0!sJ+!xs'r!v+&4`!sf-!x?&s!u\1F1!sI-F!tP%>Q26g01;eS4t!t'-!#^$RM!s%R[!xxC!s$CS4u!vg,fpQ4qg01=LS4v!vq0u!uH%u!vq+w!vq5!sJ+!vq'x!vq,!sf,!vq&y!vq4!sI,!vq-Q4t!s?,!ty,!#>t-g01=fS4z!|o%2<fWO3S4{!#^l&!z<$|Q2a!#A@&}Q!sR%1Q2<fKO3S4~Q4|Q4L!sG&50!sG+1afLO3S51!#`I&aO2Q2s!sO'2!sO&uQ1HfZO3S53!sO'HO2Q3!#CY&54!#8x&!#\3$!#@d14Tf1!#ZJ,55!#@CB!#UJV4:Q!#UE+!$,6%2S5!#VV'5!#UMA56Q45g01>WQ!#@z+DO2Q14Q2@O1O3S58!#Uj'S59!#<Z'59!#<THS5!#<E'>Q26f0f!tp$;Q2_f1!z6&!sA&1f2O2S5<Q!#OS$!sA$!#<B4S5=f0f|!{$&7O!tH%!#;z1[!#Ms'!#K0$[i2\!s9+!#;{$\i2]!s9+!sk%]i2^!s9+!uB%^O3i2_1K!uC$_f0O1Q1TQ4r!s+$s!#6l+4f!~},!#7024j!sB-!#6[6!sD,!#6N1tQ!#68,tQ!#5x2S5>!tV$x!s+$y!t\0!|m,!t\5!sB,!t\7!sD,!t\2u!t\/u!t\2S5?Q!#7W1v!so%v!#3d&5@!#3d4!sJ+!#3d%5A!#3d+!sf,!#3d$5B!#3d3!sI,!#3d1!s?+!#5_/0Q5Ag01?:S5C!ty0w!sU%w!zO+!tv3!sG+!tv'D!tv,!sc,!tv&EO2S5F!ty2!sL,!ty2!s?+!ty'S5GO2Q4vQ5FQ5G!#Ma/!#5f,YO3S5HQ!#5O0MO3S5IQ!#5C0NO3S5JQ!#5/0\O3S5KQ54p-0!#4v9!#4a[!#3|G!#JM&:!#3}&kO2S5LO3S5M!#3x,N!#dG,?TS5O!t@9Ng01@8S5P!sE7f4O6S5QO7!#4aHi2`4__p!#^B$`!v>->Q!#4f&1`f!u$'R!wy%!$@|$>Q!#4m&1`f1!sH$O2S5T!#\z$!#J?9!sr$!yc'~!x|%~!yc+Uf!#z6$f7O4!#5A4!#54$!#5#$!#4r$!#4e&O3!#4b05B!~~0!|/,!~~5!sB,!~~7!sD,!~~2v!~~/v!~~4V!tT$E!tT0!{b,!tT5!sB,!tT7!sD,!tT2w!tT/w!tT0S5WQ!#4R1x!sm%x!#4R'X!~Z5!sJ+!~Z%!wr,!sc,!wr&Y!#4O3!sI,!~T2!s?+!#4O2YQ!#4J1y!sP%y!#4J;!sG+!tn3!s`,!tn&ZO2S5[!tq2!sL,!tq2!s?+!#4G+\!#4G%[Q5\!#4G:[O3!#4D1OO3!#4A1PO3!#4>1^O3!#4;x!#Av@!#4204_O2S5]O3Q49Q!#A|'!#4{PyO3S5^!#B_'_O7S5`!#Am+!#4n9QQ5`!#4NJ!#4F526!#4A$4_O2f1!w~%!#4T&HO2S5a!x-%bQ1Tf3!sX,1!sX%!sB$cQ!#4g,!s[$dO2S5eO2!#4hD!x5$p+01!$%a$!s0$!#;q'f!s5$!#4sg!#3?'!|M,!#3?4!sB,!#3?6!sD,!#3?1x!#3?-x!#3?1g!tL0!|$,!tL$S5h!tO0!sE,!tO7!sD,!tO2y!tO/y!tO-S5i!#4f2z!sk%z!#4f'j!~v5!sJ+!~v3!sc,!~v$!#4c3!sF,!~p2!s?+!#4c1!v7+!sG,!v7&k!#4|2{!sH%{!#4|;!sG+!u+3!s`,!u+&S5l!u/2!sI,!u/$S5m!u2,!sB+!u2%S5nO2S5oO2Q5CQ5lQ5o!s/$mQ5ng01@\S5!#iv$!$Bc&=Q1D!#WW$5qO2S5r!}13eO2S5sf|!t6%|Q1`Q5s!#>c%t!uA-!#V<I!$6i>S5uf}!t6%}!uF$S5v!}[$12_i2a1z!|D$a!tm+Q2Y!tn&w!v~-`Q5w!tn&x!tn$!#mVL4GQ4JQ4KQ4MQ4NQ4OQ4PQ4QQ4RQ!#nR2!#n$v!#9o+!#5\,!s%+hQ3JQ!$1}&g01A:S5y!s1&cS5zQ!$&^&5{!$38,]O1S5|O2S5}!$2~'!s]$Q!sX%1CQ1;!#Se$~Q3^O3S60!sM1{!$3a-!s:,[O3!s4'~Q3aO3S61!$Jy&Q3cO2!u$2!$4X&N!s+$O!#lp&62Q!th5~Q!$6N,!tA,!uK%VO2S63!$5C+!s}$62!tt9ZO3Q!tf,!th+!$56&O3!#qk>i!$3]-f5Q3k!#qa$!$4=8m!#r0-O4!#r,[!$+O_43O3Q4=!#pTN!#?F\3!#?F&eO2S64O3S65Q49Q!$0kP!sr$65Q5L!u+,7!u+Z!#M?97O6S66!#t~G7O2S67Q49!uR&3AO2!tdL!ueA=!$/S06!#s4a1!xs'y!#C_$67!#s?2!s}W!#Ql%!#g1L!#fe34W!#80<!s$1S69O2S6:!yJ$0!#uM38!u4[5uO2S6;!zIT!{4&!sd$<!xc+!#v{&!#w#\!#FX3!s%'!$1W'3!$1W+5O2f4!$1W-!#<z&5!|v&=!#G0-Q6=!#T=%O2Q1>f7Q26f3!zt%2!t'&6!$,F%!sl$6!#G'$6>f5O2Q26Q69f7!#=['5uf6!t'%6!#?7%!#GI'!s+A!#xj=!#Gy'3?fIfH!#?^%!#uj&p+01\fNfOfXfZfwp+01@O<!#Gs9U!s+$V!s+$T!s+$W!s+$X!s+$Y!s+$!#xP$!#xJ-!#x\$!#xP:!#xJ-!#x\$!#xP:!#xJ-!#x\$!#xP7012_Q4dg01BLS6?!uf%4c!#Pf:]!#Pf3Q!#Pf3R!#Pf3`O3Q54!#kj4!#9v$!#9p+!|;@{!#5=+4c!#5='!{J;Q!$2c%cO2f!$4K$;S6!w$%!#L_Cf0O7Q5ne!#<s$!#Lk7j!#H4,!#J~6!sD,!#J~1z!#J~-z!#J~-6A!t-0!#GQ+!#]V$6B!t12!sG,!t12{!t1/{!t1+S6!#}f3!#GM'!#L/%6D!#J%4!#Gq+!#J%1!sc,!#L/8!sF,!#L/1!s?+!#L/8j!sG-!uq&EQ!#v21!#HF'!#L/:!sG+!u+3!s`,!u+9!sF,!u+2}O2Q5v!sZ&!|+:_!|+4S!|+4T!|+4b!#Yl2!#Ge2Q!$TH+Z!#F;%FO3S6G!#F8763Q3b!#DjEn!#uq-!#Zv|67!}k'iO2S6HO3S6I!#ZyY6IQ46!#BVM!tmO!#?''!#>P$S6JO1S6KO2S6L!#\z%!#w'&S6M!#Cxp5O6S6N!#>3D9g01C5S6O!u09!s%+2>O1S6!%Mq,S6QO2S6R!vZ+S6S!v]-59!#>oW`S6T!zu1>!#=N%2!x\&U!#><0U!$Be%O!$_|$`f3Q6KO!#y]$Q1>f5Q26f2g01CXS6Vf4Q6Q!}['>Q26f3f4O2S6WQ2_f4!#z;2!#=wB`S6Xf0Q26Q6VQ!$0U%!vR/?!#Cs,2!#3n$O2S6YQ4hp+01E!#{3&!s-$Tp,4SPABO!$7I$!#_0I!#9A5!#7r$!#5H+!#7r1|!#7r-|!#7r,Z!sh2!#W0+!#a#$6[!sk,}!sk/}!sk&S6\!#8]2!#o]+!#8]%]!#6W4!sJ+!#6W%5U!#6A3!sm,!#6A1!s?+!#8G6!u=%!sI,!u=&^!#8I1!#BQ$2!#cf%@!#8O:!sM3!#8U1!sl4!#8[7!sL4!uF1!sE3!$/j8!#8n-a!#8n3U!#8n3V!#8n3d!#8n5!#8q4X!#8q,!s/%\Q3aO3O3S6_!#X3963!#9W,b!#VpMj!$cI/6`f1Q3m!#9<x!$Gk+!$/~$6a!#93ZaQ46O3S6b!#96K!#86r6O6S6cQ!#6z/!#:YV6a!#YC+67!#;Z-!#7y3!#OlY`S6d!z04>Q26f!#oA02!#7x24!#7x+S6eQ1>f6!s\$Q6Vf5Q!#9}$f!|U%UQ!$[3%f6!sl%3S6g!t4&4f5O2S6hQ2_f5!#88>!#O7B`S6if0Q!#7m$,2SLp+01G!#7r7p,3ESL!$I66!#7xK!uI$~!#6m-~!#6m'j!sH+!#35%nO3S6k!s90pO3S6l!#7>1p!#r11!#7D&m!#5L%5f!#5-/!sQ0!#5-;!sL0!#5-4!sE/!#7T2!t~'A!u9&n!#mu1p+01B!sf+B!t~+o!#7L7!sP/!#7L5!so0!#n2&6p!uG5!sO0!#n8$6q!uJ0!sH/!#n>%6rO2S6sO2S6tQ5CQ6pQ6s!s/$qQ6rQ!#n<$4n!{d+Q5uf0!{e%!#Yq$O2i2b1!$x]$bS6u!sY&2XQ4jQ5qO2!sa/Q5!$HP$Q5s!#WV'012aS6vQ2S!$I2&!$^Y'Q4j!$^W-!$IR'6wO2Q2Z!s6,x!$eJ-]!sn,!$^K,6!#vp$Q6x!$^H/Q2c!sU,!$^@,!sU%6Q6x!$^@/Q2g!sU,!$]f&6w!$^8,Q2j!sH6xQ4j!sH+6!#4q$!#J2$!#o%L!$^U~!$^UD!#oS/!#oV6!#=#4!#o;&5|O1S6yO2S6z!#ms0PQ3^!#lt'63!#lw,aO3S6{!#n]=5}!sq'^!#>?3Y!#>H3[Q6{O3S6|!#mqY!$`d,6O2S6}f6!#n%,3!s2-6Q3gO4f1Q6`O!#mi[!#e+a{Q49Q43!#dyH3!$v146~!#=3C!#ora!#?v&6HO3!#o}6:O3Q43O3S7!#h6&!#p$x!#mK%>O2S71!#k\/S72!#@S:8O6S73!#T'haQ!#Sc474!#BSp9O6S75!#E;F4VO2S76!v#$O!tn'RO3S7!v5,8!#npb!%$y$!w9$9Q49Q7!$ON'7:!#WvrZO1S7;O2S7<!w+%79!t;+=!|s`!#nn%!$6/&64O3S7>!}%H7>Q45Q!#nq,S7?!#nt-!#nvZi2c4__x!sF%c!#FD$i2d4__p!#<V$d!#7a;!$zG-!#mh'!#;n/!#ob&!#W[$4iO2!#oj+2O2S7@f7!#om33>f4O2S7Af8O2Q!#G4$;Q26f8Q!#G&%26f8f9O2S7B!#Gf%8Q7;O2!s:%C!#>x+1`f7!#p`$7D!#=`$7D!#oZP!#o`Hc!#G[$!s+$d!#G^$3BfO!#C_%,2l!%R<,Q4hfPfTfUfd!#Gn15LO!sU$3LOCO?!#Gv4i2e2r!xI%ei2f2q!s2%fi2g3H!x\&gi2h3H!xo&hi2i3H2!$UK$ii2j3H2!$Uk$ji2k3H2!#lQ$k!s+$!#q-~!#q-iQ4mQ6?!$e9$!#V':c!#V'3W!#V'3X!#V'3f!#py$!#oQHS7EO3O6p+01Bf0O6Q6r!#o[5!#If,pO3S7FQ5CQ6oQ!#GY>pQ!#G2,!$gN$5qO2Q6v!$~H$!$hK%!$~E-SL!$~E1!$ho&7GO!$~E%!s8+H!#Fp/!sv/!#Fr,7H!|8&H!#Fr2!sW/!#Ft,!sW%6Q7H!#Ft2!sW/!#FT&7G!#Fv0!sJ8H!s<$!sL+7G!s<%Q!#Fz~!#Fz~!#Fz:!#F}3!#Fj'!#F$4!#\d/!#F$1\Q!#Fu&O!$6\?!#H'&6yO1O2!#G}2!$6b,3XQ!#Fu&!#FqZ7O2f7!#^,,7If4!#Fq,2Q6}!$6$-g!#G7-S7J!#G-D!#EG~!#^E&3zQ!#D{d72Q75!#A7D!#CHr:O6S7KQ!#BZF!#AzD!#A/,!#BDV!vi%!#az'S7L!su+!#@U2!$0O_ci2l4__x!sF%l!#@]$!#@UA!#@X17!#@X$7!#@X8!$1<$7@f8!#@F65!#?j$!#?{%5!#q]0<Q26f9Q6Vf6!#qX+26f9f:!sY+9!#@V$:!#`w'8!s<%!tZ$3!#@g/8!#@g%M!#7U%M!#@gV!#@mNl!#@sP!#nX$!#@xD!#av%!#?%$!#av4e!s+$!%Bb$g!s+$!%>X$i!s+$j!s+$!#@O~!#@OqoQ6?!#;9$4cQ!#?-En21110000102!s/$!s'$!sF$R!sF%0!sFB1!sFb0!sFvQ1TQ!%-D%TQ4]Q4a!#eC2!%,Z,!#ue1!s?+!#e7-g01D5S7N!%ov-v!#h}%t!%ovUyQ1`fy!%ov5tO2!$u^%qQ5!%q5/w!t=&uO5fqQ4wQ4vQ!$rU%g!t]$!uY$g01DPS7Ofx!s7%X!#43&>!uv+!|T,!#dc+!#g3%7P!sv,0O2S7Qg01F<S7Rfyf0!#3Y%!#3?$wg01GgS7Sf0O1O3O2i2m2a'!w`$mO!#vn?XO3S7T!#Gl1LO3S7U!#Go1MO3S7V!#Gr1[O3S7WQ54Q5:Q5=f0f}!#mO&O!$zP5!s+$!#m<E4xQ5?!y=%5AQ5V!wB/y!t/&wO5f0Q5DQ5CQ!$iE%!vJ$xO2S7!s6$7Ofz!s5%Y!wC3!v{%7QQ7Rf{!vl2yQ!vg,!va'S7ZO2S7[!$Y=$7XQ7[Q4vQ7YQ7Zg01IMS7\Q12!s%$!&1k%f0f!&?%%26g01IgS7]f0O!$hW,1`Q!s9%g01KRS7^!tD$2S7_!t^%!tK$0Q1IQ7N!%v}&Ifz!#8j'7]Q1IO1S7!$ki,1`Q7`Q7^!s@$O2S7!$d@$7bfm!xq;Z!#M\3N!#M\3O!#M\3]!$?W%!vs%!$i<S!$uG+!$v\=5_O7S7c!#>dH!tY&5SQ!$tM$5eO2S7d!#;?4f!#sQ$!u@$!zeQQ7beO4O4!#Og4TQ5EQ5W!zq&YQ5g!zq/{!zq&y!zq%Z!zq$j!zq,zO2S7e!zq&|!s5%f!zq?}!zq2{!zq8gO2S7h!zq&eQ7h!zq$fQ7gQ!zl7}!yo-!zg$!$A5'!zOA|!s^,!$eJ,!z7'ifo!z7;\!z74P!z74Q!z74_!z7b!$nc+!ypSbQ!ye=B!yeXi!ye=hQ5i!ye&kQ6A!ye/!#6a&{!ye$!#;s%f!$F+,!$mB$5CQ!$ED%!y{$|O2S7j!y{&~!s5%k!y{>!|3$!y~2}!y~4S7lO2S7!z-$n!z%&jQ7n!s/$kQ7m!z%$0Q7l!#W^%6Vf|g01M=S7o!y8%p!yd$!#;W3Q7p!#Fl%p!#;Y'q!uE+!sD$S7rQ7Rf~!s3&sO2S7t!t{+|Q7SQ7pO1S7uO3!t_$qQ7t!s/$rQ7s!th&10!u{-!v+/!&BX'Bf2O1f1f0O3!#{k$!{V&f1!uJ+!vK$Q!uH'!$~y$Q7vQ1`!s^$2S7w!vg%i2n1n!vY$nO2i2o1A!s3$oO2i2p3cls!s5$pQ1D!tm7!td/E!t`,A!t`6f~!t]+!#zw%7xQ!tT'!tO'!tJ%!|i%!t=,!t40!{>%!t7&@!t7'!}z&!t:'}!t:+!#:{$Q7y!%Jk&!yX'!tC'Q1H!#3D/~!sy1!xc/!$}d$7zfq!#^f%!$nK-5s!$=#+!$n6-!th2~Q4e!sm%!|,%Q7!$pg&!}t$_!tc$!$mX&5w!$>e+!$mB~!$mB~!$mB8!s%%!$kF662Q6z!#|Q+0!sC43O3Q!#|W7K!#]^263!#},$7|O3!#]},{!#}L+6z!sl+O!#\VE!$jp%2!s624Q6}O4!#\?-!s+$7I!#|V/7Q3g!$k<~!$k<&:!#z=6Y!$k<~!$k<1Y!#sb%}!$=LY7}!$k1g!#u$@1!#vZ/!#^bG!$j-a5^!tA1!sr_!#{8$44!srg!w;&9Q!#yh'6!s}3!x{X!$jT$!z@'!#}4$56!y2$O3S7~!#ypH~Q45Q!%1N'!$ic0!#`<`!s+$!#`4&!#4Q:!#_a'!%no+f7O2f6!#_h37D!%uG+1`Q7D!$im-Q7Af9O2Q1W!#_R%4Q1H!sm%Q7BQ!#y,&f7!#8w+8!#8w&8!#T7$Q80!#yI$!&<0$!#y;w!#_L%f0Q3B!$j%$!#_E5p+01!&>5$fNfOfYf[fx!#y6D!s+$!$j=~!$j=rQ!$j8D^!#JN3R!#JN3S!#JN3a!#x=N!$hh%7z!#Hg$!#Hk%g01N!#9Y$uf|g01OAf|!$}k&!#I366BQ6C!#I3$6EQ6Z!#I3,!#Q1%3!$e9$!#I6,j!$V^,!$ie$4vQ!$Uu%gQ1ff~!sw%7Op+01!$VH$!#I3@B!#I30!#Ey%!#P63O!#[d=`!w84T!w84U!w84c!w8&TQ6X!$J7'+01F!$J27!$Z~^6[Q6\!w/&^Q6j!w/2B!$GT+@!w2,!$Kj'!$VX/l!w:+m!w:+!#H&$!w=-C!s8+!w@@D!w@5B!w@Rb!w@4V!w@4W!w@4e!w@&dQ!$NQ5H!wE8!$NQd6kQ6l!wK&nQ7F!wK2D!wK,B!wK%!v2,4n!#NW$!w^&!sN'C!w_+C!#Oa&81!w\0CO2S8!w_-E!s;+3!wbBF!wb5D!#R4484O2S85O2S86O2S87Q5CQ82Q86!s/$3Q85!#MG%84Q4j!#Qx94j!#9A$4j!u=+8!u=+!sD%!tc%E!s3$O2S89!tg/CQ7SQ4jO1S8:O3Q4vQ88Q89!yJ;dO3S8;!yM2XO3S8<!yP2YO3S8=!yS2gO3S8>!$^FE!$#z-bO3S8?O3S8@Q3cO2S8A!&Ct,8B!$oy7!s1%j!#~b-!#HvE!#B3D56!$@{4!#FLY6c!#A_A9!$@R+56Q!$lf,!$\gb7!$?+08C!#EDe4:!#ED'!$EV+8D!#EGf!w?+HO3S8E!#E<G8EQ45!wi,!#E<+!$_/X!zn3!#Cy$1!$o_54Q6Vf2!#}$+6h!sS&3Q7;O2S8Ff5O!$oq&4!#}n$4iO2S8G!#DC%G!$^h_f0Q6Y!#Cl-4h!#Co,,!$=x<!#7EO!$YK0!#5<'f0!#7`%aS8Hf0Q8:g01Q8S8IQ4jO1O6!#@]8!#7T,p!#7T$81Q!#5g?!#{:$!#5i7!$7R$2Q2_!$7r%!#5m%J!#8++!sH&!#5o%!s5&O2S8K!#5q2!sB%1!#5p%JQ8K!#5p/!#5a$!#5R$!#5C$!#548!$lW7b!$l>E6_O!$5JE6`f1Q!$4RF!$22[!%?pB!$Lt%7!#4OK!#3zD!#3B,!uD;!$1l+!$jG+!%;7s!${R&!~I06Q26f5Q6Vf3!$0K/5f6O2S8LQ26Q8Ff6O2Q!$j+$8L!$KV%!~9C!#OCH!~E7!{U&!~JF!#Bo%;!~PWpQ!~8$!|%+Q8I!|3'!~<8!$+@'0!$'XA0!$,$A!sF\0!sFvg01RaS8M!w2$!'V/+xfwfvfuQ1RQ1IfsfafiQ1!'7@$RQ1IO3S8Ng01T_S8O!s<'2Q12p-0f0g01U;S8Pp-0f2Q3GQ4Ci2q1pn0112b!tN$012q1012pi2r7ab_kindi2s7ab_addri2t7ab_size!s[+13012r12s12ti2u1e!uQ$uS8Qg01VgS8!ty$0O6Q4Cg01WCQ4Cf0O2S8S!xi$Q!v%%Q1JQ8NO1eO=Q1T!{{%Q7]Q1RO1S8TQ7^!s1$O2S8UQ7`!{t$Q7aQ8T!#KI4{Q4}Q4~Q50Q51Q52Q53Q54!#hXA8Rg01WbS8V!#D|&O2S8WeS8XQ8W!#igA8RQ!s^%!&q/%8YeS8ZQ8Y!#jqA!s^-2<O2S8[eS8\Q8[!#k{A!s^+!&v3%8]eS8^Q8]!#3]&!#yJTO!#Bw]!$\:%QO2S8_O3S8`!#fF/S8a!#FyI!%Nv&!%Ki'S8bO7S8c!#7/'8!#{7P!ya'f!tm'df!yZ$eQ26Q5d!zG%f!#O`$!#BR&!sO%gf2O2S8!#B<&2!y#&i!sf%j!#6b,!#|5-,2Fup,1SfO!#|4&!t$'!#tQ$!zv%25!'+>$O2S8k!$>0$!$=|:!#^2@!#]~@!#]r@!#]f=!#7VDi2v1!t]%vQ8kQ!#4W3y!#4Y$Q1RQ1bftfbf5!#4W,bO3S8lQ!#4R'8QQ8!sO$!#3,$Q!~y6l!~y/8U!~y$bO1S8m!vq%1`Q8mQ7^!s<$O2S8n!~y7!$85$!$7~$!$7o$!$7`$!~yB!~`G!~LG!~8G!}|w!}6L4U!}64oO7S8p!}6,p!}6S!|z%!|h%aO2S8q!}+%r!}+%!|p/!sE$s!|p%t!|p=1!|p>1!|p&F!|p,u!|p~!|p}!s+$vQ8u!|k5z!|m%Q1IQ1bfufkf6!|k'I!|k&v!|k'I!#>?,Q!#>:&4CQ10!s9%4Cg01YL!s3'!#>U$n0112q000310000!#@,%!s?'a000300!#>k'q!#?#6!#>^7!#>Y$!~JDv!~J/7aQ!~B'8nQ7`!~24!&50$!&4y$!&4j$5K!~2~!~2~!~2P!#y/E!#|7+!}|%w!}|,w!#<4U5af1O2Q!}o'!#</$!|p$xQ8tO2S8y!}h>2Fu!}i425!}i22F!%0@$8z!}j~!}j~!}j&z!$N<P|Q1`f|!$N<5wO2S8{Q1X!sU$iQ!$4E%if0!t+N~Q1`f~!t+5!$Hg,Z1S8|!sU&0O3S8}!$Hp'g01ZNS8~!sD-9!#hL%i2w2iv!y?$wQ4Cf0!tq[p!&+r$!%9N$!tw=Q8}!$=w+!tS'!t?,1!t?QB!t?&B!t??!v3'1O3!$5m+!v'+1!%M=$!ur&!tS$3!tSQD!tS&D!tSG4!$9w&!#rQ+!tY+4!tY&1!%>;$iQ1n!'z{$!s6+p!s62r!s62!td-F!td&!'aO$O4!sP2s!s6$4C!wG%!uv%1!tE,6O3Q8O!u{'i!x&+!u^$!u2+D!x0&Q4Ci2x2HrpB112x!yd&!up1Q1n!uq%!#pc-!uq'!sC$!ur+!#q;0!t=/!%O%=!sM/!%>[5!sl0!%@y;!sL0!%@y4!sE/!%O%,4Cf?!u+3E!sQ+E!u+'!#p<9g!#v`3[!#v`3\!#v`3jO!%OP%!$gI9!#ad38@O3S91!#a\1S92!$:Q7!&qD$!$:L/5Q3gO4S93O4S9!'4U,!#pS&!$:R-1!#p_N!#b+Y4=!&<w,!s+$!%1Q%^O2S9!%|e$S96!#R6&mO2S97!$8m~!#ch'4=!#HG&98Q73O7S99!#pKe95!&?T$9:Q49Q6a!#s_I!#qog6a!#qo59!&sn+75O8O8S9<!#e4eB012di2y4__p!#aZ$y!{N=>f5Q2_f4Q1`!#pN$1kO2!x\$!}t,f3f5O2f7O2S9=!#Ko%5!#Ua$9>f2!#q6-4!$o2$5O2f<!#eD-S9?!#eYX!s+$d!s+$y!#Hk$!~t%M!%RV$9@!tG$l!s9$O2!s,$!#V~%!$6A5f9f7fh!#qI1!#@W$!#ewG!vk$!%Q9+!#6A2!#4b-!#6A5!#5%/!#6A;!sL0!#6A4!sE/!#6A,!t]7F!sQ+F!t]7!sE/!%OU'9A!t`5!sO0!t`5!sE/!t`'S9B!#>O%!tc3G!sT+G!tc7!sE/!tc,C!#8J:iO3S9D!#8M1]O3S9E!#8P1^O3S9F!#8S1lO3S9G!#M>~!#M>Y!}f4!%}e2!$M4>f!#Bu$2S9H!%ar/9IO4!$MZ3!s654TO4S9JO4S9KO4S9L!%t_|!#9g$6PO2S9M!#9g%NQ49Q4[!$#fG4[!#:a+9NQ!#:=/S9O!#7^B!#Pc9!$hV:Q!t[G9N!#8+'PO7!v:^9MQ!&S`&!v++S9QQ6N!#<k/6c!#8~O!%%N&!#8d8!}?$5R!%sP/5R!#>:%!&`G$9!&`G%f3Q5T!}s%5cf4O2O2f6!#8'?!#7q;g!~H$!#3'-g!#7p$!'\R$fSfO!$>Z&Q4C!#Rr~!#Rr}!%t<6!#6]$!#5I/!#6]4!sE/!#6]+T!sn5H!sO+H!%_|&9U!sq0!sH/4uO2S9VO2S9W!#7Q%!st0I!sR+I!st+X!#7,:kO3S9Y!#7,1_O3S9Z!#7,1`O3S9[!#7,1nO3S9\!#7,~!#7,\Q!#J1:3YQ3!uY$]!$;6$9^!#JS56FO3S9_!sH&`!#JV-aO3S9b!#7x?3!s6&9H!%;-/9c!%[P$!sR84Tf3Q3mO4S9d!#J[F!#5|[!#4qH!#H?$eQ!&Bg0!#vNE0Q4UO3S9fQ49Q9M!#K<~!t;$!#9jQ9f!t`56NO8S9g!#I6U!$/81!#7,&2!#7,$2Q!#6z$Q8yQ1>Q!&&r&!#H|$a!~p%!#6z3!#H,<`f0Q4Cp+01ip!#bt+Ufa!#6e~!#6e~!#6e8!#5N,!#4z-!#5N$hO2S9ig01ZkS9j!#mp&FuQ25p+01J!+40$f!$jm/Q!#58$!#5%$!#4r$!#4c$!#C%8!&kGx5MQ!$f[X5MQ!#Tl8!${CQ9S!${C=Q!yb%=!%1iO7!w|,!$3md!sf<xf7f0f2!t<&R!#<y'!#aN&6!#aN16!#aN:G!#aN%G!#aN&!sP1s!s6$!#aN,!t3/7!t327!t3;H!t3&H!t3'!sP1s!s6$!t3'!#=U%!t3'8!#bY+p!#bY2!#Nj-!#bY'!x0$!#bS:p!#bS$!#Q,-!#bS+p!#bS;!#PB/!#bS'9AQ9B!u#%A!sX3!#A=/!#a#4!#OL$!#O=$!#O-$9G!#`O>!#_~3!#_Y-m!$Q3-!&_CQ!#_Tf0Q8_O3S9k!#:uK!#^?a9k!#^18!#\^l!s+$!#\VHf3Q1!$Bl&!#\>-Q!&vX$Q!#[qrO!#[q%l!z-$1S!s:$!#K$$O!s6$!#[q;P!#[qj9CQ9T!#ZE9!#Hd-!#X`5!#IM/!#X`'m!s|$UQ9W!~^+!s~3!#;<-!s~6!#IW/!s~+n!#;8G!#Hu~!#Huh!#H\'!s/,`Q9a!#sZ&!%\{<!#Gu'!#XU$of3Q!#H>?!s6-mO4O4S9pO!&NaxX!#XgY4X!#3t%q!#Xj,r!#Ilv9q!#H{/!sSB!#J3$X!#5YK!#ZLP!tJAM!#YM1sQ!#ZL>9!#[@He!uA+!#J31!#J0f!';-&8!&~g$9tQ!$BK'2!#69$1O2S9uQ8x!#=#,f2f4O2S9v!#6z'2!${e/!sg'4_O2S9wf4!#K8$4Q8iO!#Jv_1S!#ZZ&c!#Z\~!#Z\~!#Z\:9XQ9i!#l$6J!#6P'J!#Y%'x!#KO/!sH/!#KO$y!#7e'!sq0K!sO+K!sq+z!#Yt:mO3S9{!#Yt1aO3S9|!#Yt1bO3S9}!#Yt1pO3S9~!#7}~!#7}f!#Xy99o!#{~/3!#Y8?m!#ChH!#5s~!#XSI!#XE$!#5s6!#V^e!#3B$9uQ26Q8qf!~k+!#3+&8s!~X\k!~X'1fUfd!#VO~!#VO~!#VOC!}U/!}~$:0O2Q!#VG'!+W6$+01Lp,3SBK!#VF2!}b$!}S%!}D%!}5%!wg&!#VFj!'O|H8`!#>T+:1!y}+:1!$@jP!'Ni+8d!#IO$t!#U{:Sp,1S!#Uz~!#Uz]9f0f4!#Uz9rf8!#T]:I!#T]%!+oF%4!sP2s!s6$!#T]'!sy/9!sy;J!sy&J!sy'!sP1s!s6$!sy%!#UV/rf:!#UV+r!#UV2!#Jk-!#UVHr!#UV$!#TL-!#UV+r!#UV;!#K|/!#UV+!#K}&!t4%5!#Ln'9VO!#Wq'!%+43!#Kp/!#Up5!#Kk8!#QA'!$7GG3XQ91!$qz3!#9i76`f5Q93O!#VN2!#kf':2!#VD~!#VD'!'/wP!'/k$!s/%5Q6JO1!s$ES:3O2Q4ZO3S:!%F1&S:5!#WTf!$8'W1!#Wk/S:6!%IuG!t9:7K!w1BZQ!'$S'!w'0\!v=,7!'$j'S:!&%hE!$8XD!$7x,!&'#9;O6O!%Goh!#ZW/i2z4__p!+>\$zi2{4__p!sl%{!|XC!$8Q-:3f!'%[%Q9=!~E&3>f2O2S:9!%Gq$!&B7%6Q!v]$2Q!$w-$1`f5!$8J$6O2f!#[H8!#[Za!s+$z!s+${!#[f%6!+r^$dlO2S::Q3B!#3o%Q!$y:$26Q:3!s6$!#[u$Q!sR$!#[v<Mp,3DLR!#[|1@!#;/L!#;,+Q1TQ9n!#K6%!#6,-IO2Q9h!#9A,!#[>2!#K'-!#[>5!#Kl/!$9<,!#Kq'5!sl+9y!#9U,!t53!#A:-!t56!#L0/!t5'!#A<F!$6H~!$6H^!{c4hQ3JQ8AQ8B!#8w99c!#}+1!#h5+f3Q!#[n]!'#fC[Q45Q!#7Y'!#YQr9sQ6c!#X|?66O!%:]c:!#\:/S:;!#86Z3Q!#7B/!$GP$!#M[W!#6-,!#5~$!#5vB>f3Q!%VW&:3f0O2S:<O2O2S:=Q!#ZB,3!$Fq$S:>!|R&9w!s:$6!|D$!'AB$3O2S:?Q1>f9Q26f3Q:7O2S:@O2f;!#5xQ!#5lA::!}p&k!$6W%!s3&1l!#5i-k!#5i$k!~o%,2dlfSfOp!#js$3DLR!'Ac&!#[<~!#[<~!#[<1z!#5u/KO2Q:0O2!#[N6L!vR+L!#Z[&:A!sd0!sH/!&oE%:B!#[N6M!sO+M!sq+!$FK;oO3S:!$FK2cO3S:!$FK2dO3S:!$FK2rO3S:G!#G`1!{3,!%HQ4!#5;+9d!&h&0!#5-\:!#CW\!#fpF!$Uo':H!#4r$!t9B!#3|[66!#3|13!#3|m!wf8:=Q:>Q!#3$$8Q!~v$:!~ve!~p2U!zD$!~c,UO2S:I!s0$!zr%!~f$=f7fk!~c&!%9uM!}#/!|;-!{j/!|;'J!{j0!{[%!{L%!{=%!{-<!#O\&8?!$<B$:K!$<B,:L!{I9If2Q9J!$Lk$!{Ib5Q!{I|!&ff%!{I,MQ6N!t9\6c!{#166!z}R!zwJ>f2!#[~$!#;_$!xh+f2!'Vm$!',m,!#JN$f8!{6F!{0G4uO2Q!z{,!zv%!zt&9!ztW!#]0x!#<,$012xf;f0f6!#]49!#\%,K!#\%%K!#\%&:!#\%1:!#\%+!sg8L!sg&L!sg';!sg2;!sg&!#\h/!sg-M!sg&!,Id%4f<!#]&+!sM-N!sM&N!sM&S:N!#]G2!#Kt-!#]GG:N!#]G$!#[{-!#]G':N!$r@0!tT$OQ!,L[Bp+01PQ1]O3S:O!uN$O!,La0:O!,La7!s^&`!sf+!,Lg2:O!,Lg3:O!,Lg9Q4Cfq!u+,P!u+%!%H~$1V!s+$=!#e7$O!|U'f!u0$N!v$+N!%2_%]O2S:P!vk0i2|2SH!s2$|i2}2W!}o%}Q1=Q1V!sm'!w2%!s6%!#7=-1`!tQ$!s~$Q!#AK1!#`T&!tU/!$sM=!t|0!#Pe4!sl0!$-4&:R!#Bc4!sO0!$Rt-5!t54!$Rt':S!w,%I!u23OO2Q9l!$sI<qO3S:!&L'2eO3S:!&L'2fO3S:!&L'2tO3S:W!#BX;!$:+6!#Pe'4!#uH14Q3jO4S:XO4f4Q:!|d$Y!#BnZc!#blM{!#^j&!xt$!+cu+S:[!#9{[98Q66!sd\:6Q!'%3/!$:K$S:\!#^uY!#BiK!#:v$4Q2_f3Q!{w'>Q6Wf6!s0%:9f8!$:G3S:]!#]nE!#:x;!#]R'W!#]R'!}_%W!#Ng$W!#]M<S!$o8{O!|u+O!~+7!sE/!~+,^!~+5!sO0!~+5!sE/!~+,_!#3i9P!sT+P!tc7!sE/!$pu<!sL0!#NX%`!tc0!sH/!#F6&a!#_5;Q!sT+Q!tc7!sE/!#_57!#4<,sO3S:b!#4<1gO3S:c!#4<1hO3S:d!#4<1vO3S:e!#_q~!#_qe!|u'hQ3JQ:KQ:LO3S:f!$I&2K!$n^'9I!#I4-!#I6_[O7S:g!#_:p!#Qs@5!#IP1h!#IP$!srW!%$Y'!$m3'!s},iQ6c!#`Gj5!s|&!#J_~!#J_1Q!|r%!&Wv$>Q5<f4O2S:k!s3$cf!|D$Q!#_3$!sO$l!#Ji0S:m!#JlR!}H$21!}H$S:n!s6+1lO2S:o!#7&'21O2!s,$p!$:s%Op+01U!#K,&!$nT~!$nT~!$nT>!#4_/!#5v%p!#5v/!sH/!#5v&q!#6i6R!sO+R!#8K6!sE/!sn%!#_06S!sL+S!sk'!#6=9uO3S:r!#6=1iO3S:s!#6=1jO3S:t!#6=1xO3S:u!$VY5!#V\9!$|#+!#4W%H!$|2%!#Vn0S:v!#4aB!#4BD!#A_:H!#V$G!#^K,!$y+$S:w!$y1j:jQ:kQ:lf7!}I1x!}IG!$T[-[!#]8'!#A4$[O2S:y!s0$!w~$f=f7fqO!+|j$!#],^!yg/!z5&!#]&/!yX$!yI%!y:%!y'6!%&tE1!s649HO4!%=90S:z!#:mZ!$#K83O6S:{Q!#I0]:MQ5Q!#8L-NO8S:|!yEH!y?>>f1Q2_f0!#G|,!#[t$1!+`@$f5!yO'}!yO4!yI>!#[Q$!y<%f=f7O6!y5W!#[F~0!#X?&|p+01Q!#U?$Jf2O8!sf,!#WiBQ!#Wi%~p+01N!#Wi2~!#Wi;Q!#Wi%Q!#Wi7~!#Wi4~!#Wi:!toBR!to%;!#Wl%!to1;0!to<R!to&R!to7;!-+M4;!-+M8!#9,%!tl;T!tl&!#:}%!tl21!tl<T!tl&T!tl8!-+94;!-+92!t^31!t^%U!t^&2!uq$!t^32!t^<U!t^&U!t^82!t^52!t^0Q!%So'!t^'3!t^%W!t^$!u`$!t[2!sM%4!sM%X!u,&3!to<X!to&X!to8!-+Z4;!-+Z0!tI65!tI%Y!tI&4!tI<Y!tI&Y!tI84!tI54!tI-!v8&!tI17!tI%[!v;%!tF;\!tF&\!tF7!so%8!+?9%!u:&5!tZ55!tZ/!t-1]!t-&]!t-=9!&U8%!t-&6!t-56!t-+!u`&!t-,_!t-&_!t-=<!t-%`!t-&7!t-57!t-,!se5=!se%a!se&8!se58!se&!wM,!se-?!se%c!se$!sb4!sJ%@!sJ%d!sJ&!ss%!,~c&+01e!u[&e!u[$S;9f5!,~m-+01eO!#dR0!s6,;9!,jj-!sH$`!s;$!,~f&!zz,!st+f!st2!s6-!tV$f!tV&:!t%7:!t%1!v3%!t%+h!t%2i!t%2!-#4$S;;!t%7;!t%2!so/j!so2j!so&<!so7<!so/!tp+!so%l!so2!-#J$S;=!so7=!so0!s]/n!s]&>!s]7>!s],!tL,`p+02!#cM$!sZ6!sE%!#jb$!sd-!%r|2!#OS$+020p+0!$Tz$n!y|&N!y|$22!{/&?Q1I!uf$fJp+01bf>!&0J1;?O1S;@Q7^!s1$O2!&0G-;@O!#L8<p+01P!%]32p+01D!%]62p+01E!%]92p+01SO3!%q|~!%q|~!%q|j!$ok%:Q:ZO3S;A!%/f/S;BQ8bO7S;!$Hi+;C!$XIP!&/C,!zi$Df1O2S;EQ!&/9,:Pf2O2S;FQ!&-s@+02R!%}&4!zr$!#CD$!sM$!yU%25!s=$O2O2!%rF~!%rF~12v!uZ02!uZ9!#4U$!}Z72!}_2!}Z&O!}Z%3!}Z&GQ1bp+01mfKfm!}W5GO1S;H!}W$G!}W$!%{q,;H!}WBQ!}W7E!}W7F!}W7T!}W~!}W~!}WR;B!%|'$;I!|t,I!|tS;E!%{|';FQ!&-Y@+02S!|V:R!yz+!%{y++02R!|V~!|V~!|V93!uZ9!$`;:oO!#XY&o!#}q>!sM/1lO2S;J!#=D'!#oL$!so05O2S;K!tA2!#`\%!sO0!%Qj4!sE/4!%rF/j!u2220!sQ'20!$aS6!}c1S!}c7G!}c7H!}c7V!%rR@!%r%?k!$af293!&c3i4[!#:y%LQ!%nUN!$@G<!#~rE;L!#</'M!t9E!$aE,!%9#~!%9#/!#=&$4!#=&%Nf0!yy$f6!%%?'5!sA&OO2S;P!z?%6h!#}n5!#}kE!%97@28!#}h&p+02=!s8$!#mf$!s2%!#}o8<f^f7!#}oz!|E0!#zM4!|d1!#|2:!sL1!}|4!sE04!%n%?21O2Q:o!tS2!s;$n!tI91!t&+1!tI7!sE/!tI'!#}O822!sQ+2!v$7!sE/!#}OAp+01U!#3h6I!#3h6J!#3h6X!#>M~!#>M[!|m6!%]A2!+;5'^Q7|O3S;Q!$p[%S;R!sS&!s/b!+;V8aO!&dh&S;S!td?6G!sP-T!t''S!s/W!tX6XQ3[!t--U!sY'!s/PT!s/4!vYj!t:5!&hU73Z!u9-V!sY'V!u#=!s/5!s\Y!s/5!w^X!tC,!s\Y!se8!&kU+!s$~!s$D!#si?5!#?O/jO4O!&2<29Hf!-@07m!&2s%!#?pF!#T&V!#?y$!%CWI!%fr'4UO3S;W!%BA/O7S;X!$1%Y!tqG5!tqH!&1p$!tc0Y!#BFY!$l/C!$1P,Q;MO7S;Z!uvw9:!wiN!w[%!vK+O7S;[!tcxk!tcT!%;_'!#EeD!t`^!y=P!t`d!#}2:h!#HqF9!+LW+!so<i!soH!&\u&!%K^0!%#m/!#IGa!#?F5TQ26Q;N!#_2$\Q!%?Q$4!#D;&26Q;O!&#M$6Q5d!$8&%1>Q26f6!,2_$_!+bN&1]!#EO+!#J4$3!'HS$4!se%!#JE$a!->}%2S;]!sP,6!%M1$5!sP+5!&^^$;^!$qR%!sP+7!sP09>f7!#F7/f6!+'&$_f9!s~&!%M\36!,U2$!sM+6>!sH%!&:g0!s+D!#KlC!%BK&2Wp+02R!%BP'p,!$::$Tfxp+01Kp+01Lp+01MfO!#K@&!$:H~!$:H~!$:H=!#IX0!#Ji4!sE/!#Ji'!sk43!sL+3!sk7!sE/!$:B;24!sL+4!$:B@p+01WO3S;_!#K34KO3S;`!#K64LO3S;a!#K94ZO3S;b!#K<~!#K<jhQ!#F8$;Q!#Ez%c!#C-&!s/=!%=7/]!+?I:^!#G',!#I>-d!sl7!+v`1;d!#DS:!#C;?4!#C;+4!%Ph%!$Zj+!#C;&!+?b-4Q:X!#C-F!#A]D!#@BD!#?QD!#>6D!$?R<!#\NFW!#<&4!$?Z$!#9d]!#9^4!#8_,]!,e_&6Q8qf!#dX'!#9q$5d!#9q&>!'1v$4O2Q;PO2Q;]Q!'1n,;^O2O2f9!#7K]!#7E+Yp+02T!#7A,UfVfz!#77&:!ug$!%Rw~!%Rw~!%Rw9!#5X/!#5~%!%Rt&+02:!#iU%!/UD$p+025fJ!%R{1!#5i$!#5W$!#5E$!#53$!x`&!%R{~!%R{4;A!#GP,e!#ob+e!%R{Z;D!zE'!%fN&!$l6$!#op7+02<p+02Afb!%S3~!%S3Ti2~5SEPW!'`K$~i30!s5$FpB2130i313WL4pB0131i323WL3!s3$2!'za$!sz-12!s/&!t@%i333WL2!sS$3!sSE43WL1!sS$4!sS?2!sS$53NE!t$%5i363NE!s`%6!s`'1!t5<72WB!sR$7!taE83WNI!sS$8!sSE92W!sR%9!sRC!s+$!'~x$2i3:1x!sQ113:!w|F!sF$xf=f0f8!$y{9sf<!$xh&!s;/=!s;$!$x{/sf>!$xa+s!$xD2!%56-!%VeHs!$?`$!%Dd-!%Ve+s!%Ve;!%6i/!#uP<!sM/!$es5!sl0!#jL,:AQ:!$52'G!tJ3MO2Q9@!$PE2!%-IL!s%$!#sz,!$rE~45Q:Z!#4z%S;f!#=+,!$p\~!$p\5!#O3$Q!$p9iU!$p91U!$p9$U!$p9<Q!$p9{!$|>/!yz5!%=`/!yz/CQ:J!s3+RQ:S!|v%:^!yn1T!yn$U!yn$V!yn$W!$lQ~!$lQl!$lC,!&[Q[!&Y1H!{H+!#ZOr9s!$kv?9Q!$k>I!$_g-!$jl~_!%+S%O2S;gQ!$j5T;KQ;J!|d,o!|d%o!#V_&Op+01S!$is~!$is~!$is5:_!}3$`Q:a!}3&p!}31b!}3$c!}3$d!}3$e!$gG@!$fkD!{P=!#7E0!$exk;gQ!$edTY!$ed1YO2S;h!s0$p,!$ed&o!$edY:q!w+U!#Iv1!$dg[:{!w-2!$cal!#;%&!$cHMY!$cH$!vx&!$cH~!$cH`f?f0f:!#Dk/4C!#DI&n!'@1&!sw10!sw1!sFC1!#FHJ!sFcxi3;3H!'69$3;!#I}'!t]'!#HP6w!#Hv6!#HK-Q1JQ8{O1ei3<5SEPFGpB213<i3=5SEPS!s5%=i3>!s5$!#MG$>O4i3?4LOCa!s6$!+/i$Si3@2G!|g$3@i3A2F!s2%Ai3B5F1IN'!s5$BQ1!+aG/q!#A1$fo!+b^UtQ1`ft!z~%!';H/o!/SV$ei3C3S!#O@%Ci3D3S!#O@%D!v7+!v]%1!v]2Si3E3S!#O@%E!vd2!sS6F3S!#O@%F!sS?!vE%G3G!tb&Gi3H3G!tb&H!tbEI3G!tb&I!tbEJ3G!tb&J!tbEK3F!tb&Ki3L3F!tb&L!tbEM3F!tb&M!tbEN3F!tb&N!tbEO3WIN!sS$Oi3P3S!#Q_%P!t5EQ3S!s`&Q!sSER3F!t$&R!sSES3F!t$&S!sSET3SU!#T8$T!sS=i3U2a!uj$3Ui3V2KP!sX$V!sk$|i3W2AH!s8$W!s8$bi3X1m!s7$Xi3Y2L!t/%Yi3Z2st!s2$Zi3[3RNG!s3$[!s\$}o").
Qed.

(* [comment removed for export] *)
Lemma inf_objs_wclr : forall W RNG st LB cx m m',
  AHEAP AI L RNG st LB m ->
  inf_objs AI RNG LB cx Fu Zs payload m -> munch W m m' -> wmono asegs m m' -> Forall wclr W ->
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
  split. { rewrite EOB in *. unfold A_OUTBUF in *. assert (E8 : Z.shiftr 6336512 3 = 792064) by reflexivity. rewrite E8 in *.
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
  uc_emem Wd st v m -> munch [(Zs, Zs + 112)] m m' -> wmono asegs m m' ->
  rw_cells asegs m' Zs (strm_cells (Z_to_bv 64 (D + t_cin st)) (Z_to_bv 64 (n - t_cin st)) (v_zti v) (Z_to_bv 64 (OB + t_cout st))
                                   (Z_to_bv 64 (dl - t_cout st)) (v_zto v) (v_zmsg v) (Z_to_bv 64 S) (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE)
                                   (v_zopq v) (v_zdt v) (v_zadl v) (v_zres v) (v_zp1 v) (v_zp2 v) (v_zp3 v)) ->
  uc_emem Wd st v m'.
Proof.
  intros Wd RNG st' LB st v m m' AH SH IO EM MU WM STRM.
  destruct (uc_shape_facts Wd RNG st' LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). pose proof (ablk_lin _ _ SBK) as (SL1 & SL2 & SL3 & SL4). unfold AIMG_HI in *.
  assert (SEPSF : S + 7176 <= Fu \/ Fu + 256 <= S).
  { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB ps S 7176) (FB2 Fu) AH SIN FIN ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
  unfold inf_objs in IO. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in IO.
  destruct IO as (_ & _ & (ps' & _ & PD) & _ & _ & _ & OSZR & _ & _ & _ & _ & D1 & NR & _ & _ & PL & _).
  assert (SEPD : D + n <= Fu \/ Fu + 256 <= D).
  { destruct PD as [(pd & PDI & _)|(N0 & DE)].
    - pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB pd D n) (FB2 Fu) AH PDI FIN ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia.
    - left. lia. }
  unfold uc_emem, inf_emem in *. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in *.
  destruct EM as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & (obr & E10) & E11).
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
  uc_inv Wd RNG s LB st v m -> munch [(Fu + 32, Fu + 144)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' Zs (strm_cells (Z_to_bv 64 (D + t_cin st)) (Z_to_bv 64 (n - t_cin st)) (v_zti v) (Z_to_bv 64 (OB + t_cout st))
                                   (Z_to_bv 64 (dl - t_cout st)) (v_zto v) (v_zmsg v) (Z_to_bv 64 S) (Z_to_bv 64 A_ZCALLOC) (Z_to_bv 64 A_ZCFREE)
                                   (v_zopq v) (v_zdt v) (v_zadl v) (v_zres v) (v_zp1 v) (v_zp2 v) (v_zp3 v)) ->
  uc_inv Wd RNG s LB st v m'.
Proof.
  intros Wd RNG s LB st v m m' (AH & IO & AV & MD & EM & ST & MI & FR & PFA & OK & RS & FP & SH) MU WM MI' STRM.
  destruct (uc_shape_facts Wd RNG _ LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). unfold AIMG_HI in FL1.
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  assert (MU' : munch [(Zs, Zs + 112)] m m') by (replace (Zs + 112) with (Fu + 144) by lia; exact MU).
  pose proof (magree_of_munch asegs _ m m' MU WM) as AG.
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
  mem_inv asegs m' -> stk asegs m' lo SPA ->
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
  split; [exact (ainv_rebase _ _ _ _ (8 * (n - t_cin st') + t_bits st' + (dl - t_cout st')) (fun _ => 0) AV')|].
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
  uc_frame ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL j8 j16 n0 dl trc m ->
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
