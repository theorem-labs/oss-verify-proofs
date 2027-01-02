(*           (               ),             arm 24's own helper lemmas on r2 (api r2          PLAIN, lps         ), the
   image-free and frame-only parts of the 11-15 D17b/DP/Sp/P_ibackO_aux.v (l.51-206) and P_ibackO_cl.v (l.41-110), carried to
   the r2 frame (D17b/DP/Tr2/PSpFrame: V at SPF+520, the        band [SPF+280, +520), the locals [SPF+1168, +1224), saves at
   SPF+1224, frame 1328). Arm 24's r2 bands (from the walk, src/P_A24_walk.v): the z_stream at SPF+280 (112 bytes) and the
   ib_ctx at SPF+1168 (48 bytes) (11-15: SPF+296 and SPF+1184).
   RULING     restatements, same names, sources in the comments: udigits_aux_length .. hex16_length (11-15 P_fr_note.v
   l.82-99), presP_weakenO and rw_cells_presP_keepO (11-15 PA_hnO.v l.42, l.67). Switch to       's Tr2/Sp twins when built.
   r2 change in pconsts_W24: Tr2/PSpFrame.PCONSTS is two cell runs (band A at SPF+80, 184 bytes; the prime at SPF+272).
   The parts that need A_closeXP (      ) or ZiBackStmtDP (      ) and ArmKitP.mf (      L0) are in src/P_A24_cl.v.
   Every proof is closed with Qed; no assumed statements. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec SpinePure DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_A24_aux () := KReplay.lz_vm "##`rI99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!w~`<!s,%Blocks5blockC!yh^5VmRep>!sz$inj_cellsC:!swU4D17b2DP5DPImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXT!vOW3Lib5Frame5munchK!xQA2!xq=prod!{1/!sF81C56Stdlib6ZArith6BinInt1Z3add!{n>Z!{II1!u6B1!vBbwmono!u:<2leC;!x=]2Sp7PSpPres5rpres!w325Logic3and00!tR>tC!s]8not!us[4Step8rw!|U%I!va[Cells4cell00K!skf4C!#6Y?7Z_to_bv!t9g2C!#:}d9d_sched3!ssjalloc_n!uUg!{}X4!t]$Prelim7zlength!#4|V6Common3Dsl8DslBytes4byte!ssf!vJ%!w=$_ext!w?f5d_cfg!}P82ex!#;j3!s@'q!#<+=3nat00C!#=3;!vy&!sF13Nat3subK!s|@2!sEA1!ySg5!u0<3app!sC,5Lists7ListDef3map!#4s;6of_na!#4^[!tl%:cells_size!w[9or00!#<m^:R!#@C$Rep5RLIBC!ssj4RCTX!srj6RERRNO!stj:RSSP_GUARD!sxj8RGOT_SSP!#=/`B!#:;&_transport!ys34Znat5Nat2Z9is_nonneg!#?X?1I4!si&9micromega:ZM!s1';!s~%!tz$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2I!sD?!uz75Tauto8GFormula08I!uIC7!sQ'0C!su;5eKind!#Ea<uni!t\?4kind!u~8!t|34K!t|L!su77EnvRing5PExpr!vz8!sI2!y1E3Op2!spG!#G0=!v=$!sF=!#Os&2!v?F5!sJF6!sJF3!sJF1!x~<8B!sJ&!sH6!{m-CZ!sT$Checker_soundK!#=E:1!yu=bool!#LX>!sF$1!tZA=!tZ0!sR6!|e&4f!{P5!ts%4Tru!#XzY!#66+=disjoint_from!#L'i>rpres_!#79&K!#<k:2!um+!#>Y$4List2In!#VEj8blk_addr!swpsize!uI<1!s@83a!#3v9!~965!#7#?!t-92ex01!#O\78eq_ind_r!#;T'5Arith8PeanoNa!#Du$add!sF?7add_0_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** renderer lengths (11-15 P_fr_note.v l.82-99,    )                  *)
(* ===================================================================== *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_length. reflexivity. Qed.

(* ===================================================================== *)
(** ** the three lines (11-15 P_ibackO_aux.v l.51-99)                     *)
(* ===================================================================== *)
Definition ib_init_line (wb rc : Z) : list Z := s"inf_back init wb=" ++ sdecZ wb ++ s" rc=" ++ sdecZ rc ++ nl.
Definition ib_wb_line (wb inn pre rc rce : Z) : list Z :=
  s"inf_back wb=" ++ sdecZ wb ++ s" in=" ++ udecZ inn ++ s" pre=" ++ sdecZ pre ++ s" rc=" ++ sdecZ rc ++ s" end=" ++ sdecZ rce ++ nl.
Definition ib_outn_line (outn calls stopped h : Z) : list Z :=
  s"  outn=" ++ udecZ outn ++ s" calls=" ++ udecZ calls ++ s" stopped=" ++ sdecZ stopped ++ s" h=" ++ hex16 h ++ nl.

Lemma ib_init_line_len : forall wb rc, 1 <= zlength (ib_init_line wb rc) <= 239.
Proof.
  intros wb rc. unfold ib_init_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (sdecZ_length rc) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_init_line_bytes : forall wb rc, Forall (fun ch => 0 <= ch < 256) (ib_init_line wb rc).
Proof.
  intros wb rc. unfold ib_init_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma ib_wb_line_len : forall wb inn pre rc rce, 1 <= zlength (ib_wb_line wb inn pre rc rce) <= 239.
Proof.
  intros wb inn pre rc rce. unfold ib_wb_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (sdecZ_length wb) as L1. pose proof (udecZ_length inn) as L2. pose proof (sdecZ_length pre) as L3.
  pose proof (sdecZ_length rc) as L4. pose proof (sdecZ_length rce) as L5. cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ wb). generalize dependent (udecZ inn). generalize dependent (sdecZ pre).
  generalize dependent (sdecZ rc). generalize dependent (sdecZ rce). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_wb_line_bytes : forall wb inn pre rc rce, Forall (fun ch => 0 <= ch < 256) (ib_wb_line wb inn pre rc rce).
Proof.
  intros. unfold ib_wb_line, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

Lemma ib_outn_line_len : forall outn calls stopped h, 1 <= zlength (ib_outn_line outn calls stopped h) <= 239.
Proof.
  intros outn calls stopped h. unfold ib_outn_line, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (udecZ_length outn) as L1. pose proof (udecZ_length calls) as L2. pose proof (sdecZ_length stopped) as L3.
  pose proof (hex16_length h) as L4. cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ outn). generalize dependent (udecZ calls). generalize dependent (sdecZ stopped).
  generalize dependent (hex16 h). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma ib_outn_line_bytes : forall outn calls stopped h, Forall (fun ch => 0 <= ch < 256) (ib_outn_line outn calls stopped h).
Proof.
  intros. unfold ib_outn_line, nl.
  repeat first [apply bytes_ok_hex16| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

Lemma mod64_mod32_24P : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

(** a note's argument slots: PA_i from its range, PA_lu from its range *)
Ltac li24P H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_24P].
Ltac lu24P H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

(* ===================================================================== *)
(** ** the hooked D-state (11-15 P_ibackO_aux.v l.111-135)               *)
(* ===================================================================== *)
Lemma dinv_hook24P : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.

Lemma dinv_t24P : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof.
  intros d t [W L A H0 HB HI]. constructor; cbn; try assumption.
  destruct W; constructor; cbn; assumption.
Qed.

Lemma dinv_hookw24P : forall (d : DS) t bl n, dinv d -> ids_ok (d_blocks d) n -> d_alloc_n d <= n < 2^31 ->
  dinv (sd_blocks (sd_t (sd_alloc_n (sd_blocks d bl) n) t) (d_blocks d)).
Proof.
  intros d t bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.

(* ===================================================================== *)
(** ** list and cell facts (11-15 P_ibackO_aux.v l.138-206)              *)
(* ===================================================================== *)
(** sc_win (the fourth block from the end) is in the library's arena part *)
Lemma lib_arena_winP : forall (LA0 : list block) b4 b3 b2 b1, In b4 (lib_arena (LA0 ++ [b4; b3; b2; b1])).
Proof.
  intros. unfold lib_arena. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia. rewrite firstn_app_2.
  apply in_or_app. right. cbn. left. reflexivity.
Qed.

Lemma rw_cells_4C8P : forall m A w1 w2 w3 w4, rw_cells psegs m A [C8 w1; C8 w2; C8 w3; C8 w4] ->
  rw_cells psegs m A [C8 w1] /\ rw_cells psegs m (A + 24) [C8 w4].
Proof.
  intros m A w1 w2 w3 w4 H. pose proof (proj1 (rw_cells_app psegs m A [C8 w1] [C8 w2; C8 w3; C8 w4]) H) as [H1 H2].
  split; [exact H1|]. pose proof (proj1 (rw_cells_app psegs m _ [C8 w2; C8 w3] [C8 w4]) H2) as [_ H3].
  cbn [cells_size csize Nat.add Z.of_nat] in H3. replace (A + 24) with (A + 8 + 16) by lia. exact H3.
Qed.

(** a silent fragment's footprint, pointwise *)
Lemma munch_ptP : forall W m m' a, munch W m m' -> 0 <= a < 2^64 -> outside W a -> m' (wa a) = m (wa a).
Proof. intros W m m' a MU Ha Hout. apply MU. rewrite wa_unsigned by lia. exact Hout. Qed.

(** a footprint piece no client address meets drops out *)
Lemma rpres_dropP : forall LB SP (X D : Z -> Prop) m m',
  rpres LB SP (fun a => X a \/ D a) m m' -> (forall a, D a -> rclient_addr LB SP a -> X a) -> rpres LB SP X m m'.
Proof.
  intros LB SP X D m m' PR HD a Ha HC NX. apply PR; [exact Ha| exact HC|].
  intros [Xa|Da]; [exact (NX Xa)| exact (NX (HD a Da HC))].
Qed.

(** scratch_ok reads the table only through its four flags *)
Lemma scratch_ok_flagsP : forall m (d d' : DS) LA, scratch_ok m d LA ->
  zt_in_ok (d_t d') = zt_in_ok (d_t d) -> zt_out_ok (d_t d') = zt_out_ok (d_t d) ->
  zt_dict_ok (d_t d') = zt_dict_ok (d_t d) -> zt_win_ok (d_t d') = zt_win_ok (d_t d) -> scratch_ok m d' LA.
Proof.
  intros m d d' LA (T1 & T2 & T3 & T4 & R) F1 F2 F3 F4. unfold scratch_ok. rewrite F1, F2, F3, F4. tauto.
Qed.

(* ===================================================================== *)
(** ** arm 24's bands and window on r2 (11-15 P_ibackO_cl.v l.41-110)     *)
(* ===================================================================== *)
(** the two bands of target_run's frame arm 24's library calls write: the z_stream and the ib_ctx (r2 offsets) *)
Definition ibS (F : actxP) (a : Z) : Prop := (ac_sp F + 280 <= a < ac_sp F + 392) \/ (ac_sp F + 1168 <= a < ac_sp F + 1216).
(** what the arm writes above SPF: V and the two bands *)
Definition W24 (F : actxP) (a : Z) : Prop := winVP F a \/ ibS F a.

(** three adjacent chunks as one junk band *)
Lemma band_of3 : forall (m : mem) (A A2 A3 : Z) (c1 c2 c3 : list cell) (n : nat),
  rw_cells psegs m A c1 -> rw_cells psegs m A2 c2 -> rw_cells psegs m A3 c3 ->
  A2 = A + Z.of_nat (cells_size c1) -> A3 = A2 + Z.of_nat (cells_size c2) -> n = cells_size (c1 ++ c2 ++ c3) ->
  exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A A2 A3 c1 c2 c3 n H1 H2 H3 -> -> ->.
  assert (X : rw_cells psegs m A ([] ++ (c1 ++ c2 ++ c3) ++ [])).
  { cbn [app]. rewrite app_nil_r. apply (proj2 (rw_cells_app psegs m A c1 (c2 ++ c3))). split; [exact H1|].
    apply (proj2 (rw_cells_app psegs m _ c2 c3)). split; [exact H2| exact H3]. }
  pose proof (rw_cells_merge psegs m A [] (c1 ++ c2 ++ c3) [] X) as Y. cbn [app] in Y. eexists. exact Y.
Qed.
Lemma band_of2 : forall (m : mem) (A A2 : Z) (c1 c2 : list cell) (n : nat),
  rw_cells psegs m A c1 -> rw_cells psegs m A2 c2 ->
  A2 = A + Z.of_nat (cells_size c1) -> n = cells_size (c1 ++ c2) ->
  exists bs, rw_cells psegs m A [CB n bs].
Proof.
  intros m A A2 c1 c2 n H1 H2 -> ->.
  assert (X : rw_cells psegs m A ([] ++ (c1 ++ c2) ++ [])).
  { cbn [app]. rewrite app_nil_r. apply (proj2 (rw_cells_app psegs m A c1 c2)). split; [exact H1| exact H2]. }
  pose proof (rw_cells_merge psegs m A [] (c1 ++ c2) [] X) as Y. cbn [app] in Y. eexists. exact Y.
Qed.

Section W24.
  Context {rc : runConstT}.

  (** a [presP] window may grow (11-15 PA_hnO.v l.42,    ) *)
  Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
  Proof.
    intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
  Qed.

  (** cells at/above SPF outside the window ride across a [presP] (11-15 PA_hnO.v l.67,    ) *)
  Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
    rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
  Proof.
    intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
  Qed.

  Lemma W24_arm : forall F a, W24 F a -> winArmP F a.
  Proof. intros F a H. unfold W24, winVP, ibS, winArmP, P_V_OFF, P_HN_OFF, P_S_OFF, P_SAVES_OFF in *. right. right. lia. Qed.
  Lemma winVP_W24 : forall F a, winVP F a -> W24 F a.
  Proof. intros F a H. left. exact H. Qed.

  (** a silent fragment inside V or the two bands keeps what [presP F (W24 F)] protects *)
  Lemma presP_W24_munch : forall F st LA LBL m m' W,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => (ac_sp F + 520 <= fst iv /\ snd iv <= ac_sp F + 1168) \/ (ac_sp F + 280 <= fst iv /\ snd iv <= ac_sp F + 392)
                              \/ (ac_sp F + 1168 <= fst iv /\ snd iv <= ac_sp F + 1216)) W ->
    presP F (W24 F) m m'.
  Proof.
    intros F st LA LBL m m' W HP AOK MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (ac_sp F <= x /\ ~ (ac_sp F + 520 <= x < ac_sp F + 1168) /\ ~ (ac_sp F + 280 <= x < ac_sp F + 392)
                                             /\ ~ (ac_sp F + 1168 <= x < ac_sp F + 1216))) -> outside W x).
    { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. lia. }
    unfold pclient, W24, winVP, ibS, plib_w, GLOBALS_TOP, P_V_OFF, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT. lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT. lia.
    - unfold ralloc_static in NU. apply OUT. lia.
  Qed.

  (** the constant band (band A and the prime cell on r2) rides across a [presP F (W24 F)] *)
  Lemma pconsts_W24 : forall F m m', pactx_ok F -> PCONSTS_any F m -> presP F (W24 F) m m' -> PCONSTS_any F m'.
  Proof.
    intros F m m' AOK (af & rp & PCA & PCB) PR. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
    exists af, rp. unfold PCONSTS. split.
    - eapply (rw_cells_presP_keepO F (W24 F) m m'); [exact PCA| exact PR| unfold P_BAND_OFF; lia| rewrite const_cells_size; unfold P_BAND_OFF; lia|].
      intros a Ha X. rewrite const_cells_size in Ha. unfold W24, winVP, ibS, P_V_OFF, P_BAND_OFF in X, Ha. lia.
    - eapply (rw_cells_presP_keepO F (W24 F) m m'); [exact PCB| exact PR| unfold P_PRIME_OFF; lia| cbn; unfold P_PRIME_OFF; lia|].
      intros a Ha X. cbn in Ha. unfold W24, winVP, ibS, P_V_OFF, P_PRIME_OFF in X, Ha. lia.
  Qed.

  (** pscratch after an arm-24 segment (11-15 P_ibackO.v l.408-419 and l.805-816, one lemma for both r2 uses): the
      scratch, hn, the line band's tail [SPF+392, +520) and the locals' tail [SPF+1216, +1224) ride across presP (W24 F);
      the z_stream band (112 bytes at SPF+280) and the ctx band (48 bytes at SPF+1168) are given at m' *)
  Lemma pscratch24 : forall F m m' (scr hn h2 l1 : list byte) (zs cs : list cell),
    pactx_ok F -> presP F (W24 F) m m' ->
    rw_cells psegs m (ac_sp F) [CB 80 scr] -> rw_cells psegs m (ac_sp F + 264) [CB 8 hn] ->
    rw_cells psegs m (ac_sp F + 392) [CB 128 h2] -> rw_cells psegs m (ac_sp F + 1216) [CB 8 l1] ->
    rw_cells psegs m' (ac_sp F + 280) zs -> cells_size zs = 112%nat ->
    rw_cells psegs m' (ac_sp F + 1168) cs -> cells_size cs = 48%nat ->
    pscratch F m'.
  Proof.
    intros F m m' scr hn h2 l1 zs cs AOK PR SB0 SBH H2m L1m ZS ZSZ CS CSZ.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (KEEP : forall A cs0, rw_cells psegs m A cs0 -> ac_sp F <= A -> A + Z.of_nat (cells_size cs0) <= ac_sp F + 1328 ->
                      (forall a, A <= a < A + Z.of_nat (cells_size cs0) -> ~ W24 F a) -> rw_cells psegs m' A cs0).
    { intros A cs0 RW H1 H2 H3. eapply (rw_cells_presP_keepO F (W24 F) m m'); [exact RW| exact PR| exact H1| lia| exact H3]. }
    unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [| split; [| split]].
    - exists scr. apply KEEP; [exact SB0| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
    - exists hn. apply KEEP; [exact SBH| lia| cbn; lia|]. intros a Ha X. unfold W24, winVP, ibS, P_V_OFF in X. cbn in Ha. lia.
    - eapply (band_of2 m' (ac_sp F + 280) (ac_sp F + 392) zs [CB 128 h2] 240);
        [ exact ZS
        | apply KEEP; [exact H2m| lia| cbn; lia|]; intros a Ha X; unfold W24, winVP, ibS, P_V_OFF in X; cbn in Ha; lia
        | rewrite ZSZ; cbn; lia | rewrite cells_size_app, ZSZ; reflexivity ].
    - eapply (band_of2 m' (ac_sp F + 1168) (ac_sp F + 1216) cs [CB 8 l1] 56);
        [ exact CS
        | apply KEEP; [exact L1m| lia| cbn; lia|]; intros a Ha X; unfold W24, winVP, ibS, P_V_OFF in X; cbn in Ha; lia
        | rewrite CSZ; cbn; lia | rewrite cells_size_app, CSZ; reflexivity ].
  Qed.
End W24.

(** the     cells across an arm-24 frame munch and a library call that misses the image (11-15 P_ibackO.v l.617-630) *)
Lemma allocinj_cells_back24 : forall (d : DS) (m5 m6 m7 : mem) (SP : Z) (LB : list block) (SP' : Z) (X : Z -> Prop),
  allocinj_cells psegs PAEF_BLOCK PAEF_EXT m5 d ->
  munch [(SP + 280, SP + 392); (SP + 1168, SP + 1216)] m5 m6 -> wmono psegs m5 m6 -> AddrP.img_hi <= SP ->
  rpres LB SP' X m6 m7 -> (forall a, AddrP.img_lo <= a < AddrP.img_hi -> ~ X a) ->
  allocinj_cells psegs PAEF_BLOCK PAEF_EXT m7 d.
Proof.
  ltac2:(KReplay.run1z (kr_t_P_A24_aux ()) [] "#'R2p%1p%2p%3p%4p'2g0000g001<S10g002ES11g003FS12O3g004IS1!s-$lS14g005JS15Q!s%1g005oS16O1O1S17O1S18O1S19!s7%:O1S1;O1g006TQ13Q14Q!sG%<O1S1=O1pB1000S1>Q!s%$g0076S1?g007TS1@g0084S1AO1Q1?Q1?p-0!sX%g009BS1BQ11Q12g00:SS1Cg00;[S1Dg00<hS1Ef6f7O7g00>3g00?7S1Fg00?W!ss%O2S1Gg00@7S1H!s9%g00@WS1If4g00A4S1J!ua/ARS1KQ1K!u:$!s$,S1LO2S1MQ1If4Q!sY-!sQ$!s2/!vF&NO1S1O!sg/PO1S1QO2O4Q1FQ1GQ!t_'!sz6!s}/KQ!w;%RO1S1S!tc/O1S1TO2S1U!si9!sf+R!sX/V!s/'WO2O4g00B7S1XQ1GO1S1YO3O3f7f6!y5$BWQ1Cf8f7!s4$C[S1Z!t3:!tE8!s+%KQ1N!tA'[!u51!s$1S1\f6O2g00D7f6f5f4f9f8O5!wz%EDS1]Q!tOH:!s|1^!s3/_f0!t1$E_S1`f0Q1\O2!s7$F;f7f!sK$!z<%i201apB1120Q1]g00FTS1aQ1Cf<Q1DQ!y|$GZS1bg00H_g00IdS1cQ1<!to$6O1O2O1Q1XQ1bO1O3S1dO4Q1]Q!sj+I!sm$J!xL&eO2S1f!y0$bg00JJS1gQ1cQ1;g00KOS1hQ10!{p%f=O4!t'%FQ1bQ!sN-L\S1i!sN6!tS'O3!tR;9O1S1jO2S1k!tR+MiS1l!t&+NnS1mg00P6S1ng00QCS1og00RUS1p!tB11O2!tF24g00S^S1qQ1@Q1=O1S1rQ1r!vw%T8S1sg00TRS1tg00U1S1uQ1=f0O2S1vg00UQS1wg00UhS1xQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00VGS1y!$_s$zO1S1{O1S1|O1!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$6S1}Q1uQ1nQ1oQ!%a?->O4O1S1~O2O2O3!%bQ%=Q1E!%b>'VfS20Q1}g00WkS21Q1=g00XHS22Q1?Q1=Q1cQ1<O1S23Q1~O4f0O3O2!%b5-O2i214restpB012!%bW$2Q!%mJ&Q1CQ1DQ1Ef;f>O7f5!tU&>!s<$!%eg/?Q!%eT&!%e#'Q!%eJ-@!%eJ7Q!%eE-@!%eE@?Q!%e2&Q!%e,&Q1m!vX6@!%dq8Q1qQ!%dd&Q1sQ1tQ1vQ1wQ!wH;A!wH$24!wH0@!wH+Q!wC$Q!w>$Q!w9+23Q24!w19!w%1]!sw,!vW@A!vWEA!vWA@!vW<!uR&!vEaB!vE%5!vE0A!vEF5!vEC!zF6?fBO7f0!t4&B!vZBC!vZEC!vZAC!z3KD!z3jE!vl%6!vl0D!vlF6!vlE]!su,!y#;6!u9fF!u9%7!u90E!u9F7!u9A!x}6CfF!x}-F!wsKG!wsjI!u`%8!u`0H!u`F8!u`C!tWRJ!tW%9!tW0I!tWF9!tW?!w76GfJ!w7%!tiLL!ti%:!ti0K!tiF:!ti9!tF-uQ1=f!vM$!tM=M!tM%;!tM0L!tMF;O4f1!tM3!v06KfN!v0%!tb-3!tbAO!z=+!t_'O!t_E!sj2P!sj$4f4!tq5?Q1@!s5$!t'&Rf1f0O4S2<!%~=EP!#@372=f2O2S2>!sh$If3g00XdS2?g00YDS2@f2!sP$2Q1\O2S2Ag00ZMS2B!sV&4Q2?Q2@f3!sL%g00ZgS2CO2!sF%g00\!&&]7!&%;-6!th9DO2S2Ef4O!to$FQ!tB+5!tB&4!tB+]@S2G!tB'Q2GQ1eO2S2Hf5!sc%I!sc,6!sc&5!sc+^NS2J!sc,J!t}$8O1S2KO2S2Lf6!sk%M!sk,7!sk&6!sk+_`S2N!sk,NQ!sc%Of7!sc%Pg00a0!ys$!&-a3VQ1LO2!s0&!&/-:VQ1T!sK+W!sK%YO3O3S2QfYfXf8f7f6fQfPg00bAS2RQ2@f7O1O1Q1Zg00bfS2S!u-&!s=$S2TO2p-0p-0!t5'?!&'D$cDS2Ug00d0S2Vg00d\S2W!&,C$eES2X!sO$zO2S2YQ!s?$Q!s:&xQ1y!yC$!s6&yO2S2ZO3S2[O3g00enS2!y]$]Q1FQ2UQ2]Q1XQ2U!#=6$Q1@!s2$g00fZ!t>%g8S2^Q1?f2O2f1Q!s2%3O2O4S2_g00gVS2`Q1?!s[$h4S2ag00hXS2b!s;'iCS2cg00ibS2dQ2dg00jBS2eg00jbS2fQ!sQ&Q2cQ!sG$Q!sB$kFS2g!tR%l1S2h!s1&TS2i!uQ$6O2S2jQ!s4&5!&-W%S2kO3S2lg00m7S2mg00m^S2n!sK$!up$oO4g00nAS2pO7g00naS2qQ2dO1Q2a!tZ7Q!tq9Q!tl$Q2oQ2m!tT'K!tT+rO4Q2pO7Q!t&&g00oCS2s!uc:ogS2t!tKVl!tK$h!s2$rQ!u]&LO2O3!tN&g010KS2u!sk7f5O6O7Q!tc9Q!t^mT!t^-Q!tY:6O6!t{%o!sE7O5O7O7O8O8g011S!sI,eO2S2vg0125f0f2g012gg013AS2wg013aS2xO2Q1sQ!s6$4Af0f2O2Q2xO3dg014m!ty$Sf1O3O4S2yi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#=z$6i274__x3!s4$7i284__p!sP%8i294__p!sP%9!~b4ZQ1If0f!#8D&!s7$\!#;B$]!#5[+2f3O2S2zQ1MO2f5!sD/2zQ1UO2!&9k$15LO2O2!&8K$!s++125!s+$6!s+$7!s+$8!s+$9f0!t0&XQ1WO2f:!#6V&fXQ1Q!s7%fX!#4y%!&Ac$2{f:f6fQO7i2:7__arith!vB$:i2;4cstr!s4$;g015hQ2Qf8Q2TO3eO:!#<:%Xf8f7O4g0174fVfUfTfYfXf9f8fOf0g018JQ1ZfUf9O2!u\$]!u_$=f9O2S2|!s6&1If9!tg&!&@t$2S2}!~X&~!v>-}Q!#;j&2Ef9O2O2S30!sF1!#:n%2H!sF'1!sF1!#:Q%2L!sF'2!sC-!#:%%2O!sC'3O2S34O2S35O2S36O2S37O2S38Q1qQ1A!s%$]g018dQ1Af0fWO3!uJ%g019;S39f0O1!wQ-:Q2{O2S3:Q1IQ!sD%g01:Lf0!#A8%2O2i2<1b!yz$<O2S3;!x|$;]Q38Q3;g01<7S3<Q2|Q37f6Q3<Q2~Q36f5Q3<Q30Q35f4!s1$1Q34f3!s1$2Q33f2f1O4!s$+3O3!zt$]Q1Zf:f0O2Q1`f0Q3:O2O2fPf1Q!#;S$:!#;S%Q!#;N'!&@^$2!{a-!#:4$V!#:u0{O2!s7'YQ2Z!t@$2!|#$!sU8|O2Q2[!sJ+!#:~4Q2_Q!#:T%!#8C;s!#5UUkQ2mQ2j!#5B'!sS@jg01<RS3=!#6/&kQ2rO3S3>!sf&!#94+!#:8W3>!t\$o!#:$1!#;+Xn!s+$=O2S3?!s}$k!s}4s!s}[1_O2!vWPQ3=!uN,!#8f$O8Q2vQ2y!#7^$!#7R$!#7I$!#7A$!#79$!#71$Q!z+,!zq$1!zq,1If1f!|K&!#6F&!#7#%2!#KC%!#3m$_!s3%`f3!&H6%!#6\1!#6b7f0!{]&<O1O1f=f3f2f9f:O6!#6$$!#5x$O2i2=2Ha!t{$=!s+$0O;i2>3RW!sO%>i2?2H!uD%?i2@2H!uV%@i2A2H!uh%Ai2B2H!#9s$Bi2C2H!#9c$Ci2D2H!#9}$Di2E2RW!s2$Ei2F2cs!s2$Fi2G1A!s1$G!vE$!#Lc%2<Q2>Q2AQ2FQ2IQ2MQ2P!#7d%W!#7d$!u|8!s+;12F!s+$GQ3<!#Nl+!#d,2O!#\xAR!#\xDR!#\x4S3@O4S3A!t60!#X1HRO4O1S3BO!#X41S3CO4S3D!#VaSS!sw%EO!#Qn-P!#QnD3E!#Va>S3FO2S3GO2S3HO2f0!vy%fB!#5g&!#Ic+1=9S3I!|~&!#5m&!#3a?!~b%!}t%!&V01K!s21KQ!&TE'3JO!#Pr23KO2S3L!~V+!}y9!}5%Q!sS%Mf0!|<%Q3Me!s@&1DO2e!uN3Q!uIP!#7&$3L!uL-!&RH$3S3N!#6G1!tt=1IQ3K!sc,S3O!~}$!u%+!sI+!~f$Q1d!u|%PO2S3Q!sQ$e!sJ&1DQ!s=%R!s='!uTC!#H~U!uP&!x68!x0/!s;/5Q!&X:+S3!&ZT%S3T!xH3UO2S3V!#7xHh!#8[,!#WQ7!t^'3!&[l1!t;'WO2!#:B&D!wz%XQ2mQ!yp+!w|>!#C:$3OQ3U!#B:&Q3W!sn$S3Y!z3&Z!x2-!sW&Q!sW%3ZO2e!s:'R!#E+,!zS$!x#~!x#6K!vJ1!|}6[O2S3\!w[N3\!t4'eO2S3]O3S3^!vyU[!vy,[!sq&_!vy&`!vy8[O2Q3`!vy1!#H_'!vy~!vy;!{e-!{Q5aO2S3b!vtOb!zl'!uy$cO3S3d!vtUa!vt,a!sq&e!vt&f!vt8aO2Q3f!vt1!#L5'!vt~!vtD!#3p1!sD/O!{+3!wD3gO2S3h!wDOhQ!w9%i!w9Ug!w9,g!w9&j!w9&k!w98gO2Q3k!w91!#P''!w9'O9Q3<Q3AQ3Hf0Q1fQ3@f>!#:n`!#=9%!#:t&!}p%l!#<WH!#:d%!}]$mO2S3n!#<b+n!#<b'f!#<bjl!wU&o!#<UOm!wE&p!#<P7m!#<P%3@!y;%qO2S3r!#<P0fQ!s=%s!#<P~!uK$!#;NI!#:S%l!zOLp!#:S'3YQ!wq%t!zD5r!#:H%t!zD-s!#:H/f!~W~!uw%!#9jH!#9Q%!uwP!#9Q%3_!uw&u!uw8[O2Q3u!uw1!#9F,!uw~!uw&!#8mH!#8T%!uwP!#8T%3e!uw&v!uw8aO2Q3v!uw1!#8I,!uw~!uw&!#7HH!#7:%!uwP!#7:%3j!uw&w!uw8gO2Q3w!uw1!#7/,f!#7/-DQ3Gf0Q1kQ3Cf:!#7/o!#;I%j!#E|$x!#77OjO2S3yO2S3z!#77+z!#77'k!#77jx!#77%{!#77Oy!#77%|!#777y!#77&C!#77$}O2S3~!#770kQ!s=$40!#77~{!#77Tx!zLL|!#77/yO2S41!zL5~!sL%41!zL,40!#77/k!}E~{!#77T!uwP!#77,!uw$2!uw8[O2Q42!uw1!#77,!uw~!uw&!#77O!uwP!#77,!uw$3!uw8aO2Q43!uw1!#77,!uw~!uw&!#77O!uwP!#77,!uw$4!uw8gO2Q44!uw1!#77,!uw%O9g01=WQ1rQ3F!#nb$!$2,-6O!$2,0!#_|%!$1sM3BO4f6!#_'0S45O4f2f0Q1EQ45f1!#8Pg!#^lI!s5/S!#LjA46O2S47!#9;H46!#7<02=Q1EO2S48eQ48eg01>1S49!v{$}!s+$!#7<$EQ2?!#s[$S4:Q1\O2i2H1npB012H!#9ff47!v;-^O1S4;O2O3S4<!#9vN46Q4;O2S4=!#9v61E!sD&>!#9R$g01>O!u^$!z`$?g01>oQ1}O1S4@O6!ur/Q2@Q4!$3t%S4A!#::%!vG/!z~&:!#7i/!vy$B!#ed%H!~#x!v?%!#:jO!yC+!~#D4=!#:j-46O!#7n44>!uh%4B!v0$?Q!vY$!sB&A!sB0!vL8!#8>,!vL$C!vL~!vL+!#;?N!vLQ!#;?+!vL<GO2Q4C!vL9!sB-!vL8!#8k,!vL$D!vL~!vL+!#;lN!vLQ!#;l+!vL<JO2Q4D!vL9!sB-!vL8!#9@,!vL$E!vL~!vL+!#<AN!vLQ!#<A+!vL<NO2Q4E!vL9!sB+O9!$'?+i2I1T!sm$I!$Gd5NfQO7ei2J3EXT!vY$Ji2K2RL!s2$K!#{|$n21110!s#$12!s/&i2L1H!sK$!sQ%1!sQ%i2M1xn20!sV-12M000!sQ%i2N2E!sW%N!t&'0!t&4!sR'O2NC!s2$O!tV=!sR'P2AR!s2$P!s~=i2Q5NZIMG!sO$Qi2R4PR67!s4$Ri2S3SP!uI%Si2T4WM5!#|k$Ti2U4MU!s4&Ui2V4AEF!#|{$Vi2W1X!s1$Wi2X3SP'!s3$Xi2Y2LB!s2$Yi2Z2SP!s2$Zi2[2m!tA%[i2\2m!s|%\i2]2m!sz%]i2^1d!s1$^o").
Qed.

(* ===================================================================== *)
(** ** lb_remove (11-15 A_shrinkP.v l.32-53,    ; its stdpp import, here at the end only) *)
(* ===================================================================== *)
From stdpp Require Import list.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require KEv.

Lemma bptr_eqb_trueS : forall p q : bptr, bptr_eqb p q = true -> p = q.
Proof.
  intros [c1 z1] [c2 z2] E. unfold bptr_eqb in E. cbn in E. apply andb_prop in E. destruct E as [E1 E2].
  apply KEv.aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
Qed.
Lemma bptr_eqb_reflS : forall p, bptr_eqb p p = true.
Proof. intros [[r o] z]. unfold bptr_eqb, Spec.Malloc.aptr_eqb. cbn. rewrite N.eqb_refl, !Z.eqb_refl. reflexivity. Qed.
Lemma lb_remove_hitS : forall b LB, lb_remove (blk_id b) (b :: LB) = lb_remove (blk_id b) LB.
Proof.
  intros b LB. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [| reflexivity].
  exfalso. rewrite bptr_eqb_reflS in Y. exact Y.
Qed.
Lemma lb_remove_missS : forall b p LB, blk_id b <> p -> lb_remove p (b :: LB) = b :: lb_remove p LB.
Proof.
  intros b p LB NE. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N]; [reflexivity|].
  exfalso. apply N. destruct (bptr_eqb (blk_id b) p) eqn:E; [apply bptr_eqb_trueS in E; contradiction| exact I].
Qed.
Lemma lb_remove_notinS : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
Proof.
  intros p LB. induction LB as [|b LB IH]; intros H; [reflexivity|].
  cbn [map In] in H. rewrite lb_remove_missS by (intros E; apply H; left; exact E). f_equal. apply IH. intros H'. apply H. right. exact H'.
Qed.
