(*              (Part D A-lib,           ): LibRepU's laws for the deflate representation ZdRepU.srep_def:
   - srep_def_frame (LibRepU's Hypothesis): memory that agrees on the z_stream and the five blocks keeps srep_def;
   - srep_def_map: a block map that agrees on the stream's ids keeps it;
   - srep_def_cur / srep_def_cur_frame (                   , unit-d's LibRepU revision): the four cursor cells, and
     the frame law with the cursor bytes carved out and new cursor cells given.
   Every part of srep_def reads memory inside the z_stream or one of the five blocks; that is what the proofs check.
   r11 (E2a): the laws are proved for r10's exact form (now ZdRepU.srep_def0, theorems srep_def0_frame_ok etc.) and
   carried to the twin form srep_def through the twin's block ids (ZdTwinU). The srep_def laws' statements are unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdRepU ZdFrameU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdTwinU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdLawsU () := KReplay.lz_vm "#$5yI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc<!s,%Blocks5block!t:>Z00I:!t:U8ZlibSpec6zmodel6ZIface5zstrm!syi<DeflateState=d!s3%_state00I!v>V2E18DSLayout7ds_ptrs00C;!spU4D17b2DU2Zd6ZdRepU7srep_at!st_3Tr27LibRepP7fp_blks!xvW7DslSpec7LibInvD8def!ss$!zS25Logic2eq!z,Y3Lib3Mem2waC<!ula2Sp5ZRepU5zsrep!t\_5wr_atC:!t_]5DUImg5psegs!#35=Z!~hI1!w;83and00!vUl8!vU$_hzC!{}b6p_strmC56Stdlib6ZArith6BinInt1Z2lt!v1@1!s`<6modulo!t$>e!sB<3add!sC=pow!vgmgzh_addrC!#4or9ds_gzhead!zZ\3D6U4DS6u<ds6u_scalars!txt:set!tyl;!ty$array!txh9TreeM!s0$tree_lens!#7hh:dsk_range!swj7dsizesU!sti9dsk_bytes!yVkwindowA!sue:!su$prev!sslhead!thmendA!wLi=!wL$locks_hz!#3}fHookU8HOOK_HDR!tti6dsk_wr!z7napart!{}lk_inv!#7Zk;grant_at_hz!#5cs;ds_self_blk!zNe9!zN$SIZE!vji<s!ur~e=ds!#3'%!ut$!#?Aa8p!ss&C!#K5l7arr_len!#=Dw!t|m!yh4prev!vrg6p!sq$!#AR<mul!u7t7!u7&!v8xhead!v8j!#@OZ!usD!t#xBds_pending_buf!uzg=p!sx/!u$t>!u$1!#5$h8dsk_bou!#9cb7ZdLawsU8!#5w$in!svj;in_def_sel!uhj9!#7j'K!#[zB1C4!~G&5Lists4List2I!uRk!tX'i!#6Ng4Prog3blk!tlj:!w@&w!x:tprev!syrhead!ttsendC!#VJ7notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!z6D2K!#Wj;1!u\j?fields!sG%!z@Z!#BJ0!#Q0$layout!#C@jval!#N=eB!th-_within!#=X;>pow_pos_nonneg!#\;74True00!sj<:pow!sf&!#3G'9micromega9SatDivModCZ_mod!sP&!sW'!s{;7div_mo!#Z6=di!#@#<=mod!uM$bound!sMAneg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vg=1!#b]Z9LiaTuning9zify_doneK!#eI:1!#m8;:comparison!xC>7!sL%e!}s<4list01I!x`5:ZM!s1';!s|%!u[$!#nQ-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE2K!urA!t8J3!w$<8B!uN&C!yq@CZ!sT$Checker_sou!w]?bool!#wD-!sF81!t@A=!t@0C!zM<4find!vgE3!sIE7!#HqY6MemRel6!#;;$!#9H_6Segs6u8s6u_segs!t`a5cells!wM<3nat!yw>!sE$1!#U6rget!#L&s?ds_dyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4v;!t,%count!#Vdzp!t#t8ds_depth!#I,i>cell!#I++!#>_?1!#AB8or02!#Ds<sub!#yI<of_nat!#7MD!#;|E4!u1@!#;S+!tR&:!s,%_dec;Z_le_gt_dec!#:~16Specif7sum!#:~$!#{D<gtI!v<;0!vV<!#N;j;wr_at!sF%!#Pq78eq_ind_r".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** agreement inside a range keeps the cell facts *)

Lemma wr_at_agree : forall (m m' : mem) A n, wr_at psegs m A n ->
  (forall x, A <= x < A + n -> m' (wa x) = m (wa x)) -> wr_at psegs m' A n.
Proof.
  intros m m' A n (H0 & H1 & H) AG. split; [lia|]. split; [lia|]. intros i Hi.
  pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (A + i)) by lia. exact W.
Qed.

Lemma rw_cells_agree : forall (m m' : mem) A cs, rw_cells psegs m A cs ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> m' (wa x) = m (wa x)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf Hb] Hw] AG. split; [split; [exact Hwf|]|].
  - eapply LibRepP.bytes_at_agree; [exact Hb|]. intros x Hx. apply AG. rewrite cells_bytes_length in Hx by exact Hwf. lia.
  - eapply wr_at_agree; [exact Hw| exact AG].
Qed.

Lemma cell_agree : forall (m m' : mem) a w v, MemRel.cell psegs m a w v ->
  (forall x, a <= x < a + Z.of_nat w -> m' (wa x) = m (wa x)) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell psegs m' a w v.
Proof.
  intros m m' a w v C AG A0 A1.
  apply CellBridge.cell_ov in C. apply CellBridge.cell_ov.
  change (Z_to_bv 64 a) with (wa a) in *.
  assert (LEN : length (Z_to_le_bytes w v) = w) by apply length_Z_to_le_bytes.
  pose proof (CellBridge.ov_bytes_at psegs m (Z_to_le_bytes w v) a A0 ltac:(rewrite LEN; lia) ltac:(rewrite LEN; exact C)) as B.
  assert (B' : bytes_at psegs m' a (Z_to_le_bytes w v)).
  { eapply LibRepP.bytes_at_agree; [exact B|]. intros x Hx. apply AG. rewrite LEN in Hx. lia. }
  pose proof (bytes_at_ov_read psegs m' a (Z_to_le_bytes w v) 0 w B' ltac:(rewrite LEN; lia)) as R.
  rewrite Z.add_0_r in R. cbn [skipn] in R. rewrite firstn_all2 in R; [exact R|]. rewrite ?skipn_O, LEN. lia.
Qed.

Lemma cells_agree_in : forall (m m' : mem) P stride w n f lo len,
  MemRel.cells psegs m P stride w n f -> (forall x, lo <= x < lo + len -> m' (wa x) = m (wa x)) ->
  0 <= lo -> lo + len <= 2^64 -> 0 <= stride -> lo <= P -> (n <= 0 \/ P + stride * (n - 1) + Z.of_nat w <= lo + len) ->
  MemRel.cells psegs m' P stride w n f.
Proof.
  intros m m' P stride w n f lo len C AG L0 L1 St LP LE i Hi.
  assert (Pi : lo <= P + stride * i) by nia.
  assert (Pe : P + stride * i + Z.of_nat w <= lo + len) by (destruct LE as [LE|LE]; [lia| nia]).
  apply (cell_agree m m' _ w _ (C i Hi)); [intros x Hx; apply AG; lia | lia | lia].
Qed.

Lemma fields_agree_in : forall (m m' : mem) A L vs size,
  MemRel.fields psegs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, A <= x < A + size -> m' (wa x) = m (wa x)) -> 0 <= A -> A + size <= 2^64 ->
  MemRel.fields psegs m' A L vs.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros vs size HF HL AG A0 A1.
  - destruct vs; [exact I| destruct HF].
  - destruct vs as [|v vs]; [destruct HF|]. destruct HF as [C HF].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs size HF HL' AG A0 A1)].
    apply (cell_agree m m' _ w v C); [intros x Hx; apply AG; lia | lia | lia].
Qed.

(* ===================================================================== *)
(** ** the frame law *)

(** the state struct and the arrays lie inside the blocks dsk_blocks names *)
Lemma grant_in : forall L b ptr n x ids, grant_at L b ptr n -> In b ids -> ptr <= x < ptr + n -> LibRepP.fp_blks L ids x.
Proof.
  intros L b ptr n x ids (blk & LB & E & R) Hin Hx. exists b, blk. split; [exact Hin|]. split; [exact LB|].
  unfold HookU.HOOK_HDR in E. lia.
Qed.

Lemma sgrant_in : forall L ob ptr n x ids, sgrant_at L ob ptr n -> (forall b, ob = Some b -> In b ids) ->
  ptr <= x < ptr + n -> LibRepP.fp_blks L ids x.
Proof. intros L ob ptr n x ids (b & E & G) Hin Hx. exact (grant_in L b ptr n x ids G (Hin b E) Hx). Qed.

(** the five ids are in def_blks *)
Lemma in_def_self : forall ds, In (ds_self_blk ds) (LibInvD.def_blks ds).
Proof. intros ds. unfold LibInvD.def_blks. left. reflexivity. Qed.
Lemma in_def_win : forall ds b, ds_window_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof. intros ds b E. unfold LibInvD.def_blks. rewrite E. cbn [LibInvD.oblk app]. right. left. reflexivity. Qed.
Lemma in_def_prev : forall ds b, ds_prev_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold LibInvD.def_blks. rewrite E. right. apply in_or_app. right. cbn [LibInvD.oblk app]. left. reflexivity.
Qed.
Lemma in_def_head : forall ds b, ds_head_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold LibInvD.def_blks. rewrite E. right. apply in_or_app. right. apply in_or_app. right.
  cbn [LibInvD.oblk app]. left. reflexivity.
Qed.
Lemma in_def_pend : forall ds b, ds_pending_buf_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold LibInvD.def_blks. rewrite E. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
  cbn [LibInvD.oblk app]. left. reflexivity.
Qed.

(** the z_stream's cells, across agreement on it *)
Lemma zsrep_agree : forall (m m' : mem) pv S z, zsrep m pv S z ->
  (forall x, pv <= x < pv + 112 -> m' (wa x) = m (wa x)) -> zsrep m' pv S z.
Proof.
  intros m m' pv S z ZS AGS. unfold zsrep, zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_agree; [exact H|]. intros x Hx. apply AGS. lia. }
  split; [apply T; [exact C1| lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|]. split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T; first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.

(** the four cursor cells (dsl.c stores them before a call), and the bytes they occupy: next_in [0, 8), avail_in
    [8, 12), next_out [24, 32), avail_out [32, 36) *)
Definition zs_cur (m : mem) (pv : Z) (ni ai no ao : word) : Prop :=
  rw_cells psegs m (pv + AddrU.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_in) [C4 ai]
  /\ rw_cells psegs m (pv + AddrU.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrU.o_z_stream__avail_out) [C4 ao].
Definition cur_ivl (pv a : Z) : Prop := (pv <= a < pv + 12) \/ (pv + 24 <= a < pv + 36).

(** the z_stream's cells, across agreement outside the cursors, with the new cursor cells *)
Lemma zsrep_cur : forall (m m' : mem) pv S z ni ai no ao, zsrep m pv S z ->
  (forall x, pv <= x < pv + 112 -> ~ cur_ivl pv x -> m' (wa x) = m (wa x)) -> zs_cur m' pv ni ai no ao ->
  zsrep m' pv S z.
Proof.
  intros m m' pv S z ni ai no ao ZS AGS (N1 & N2 & N3 & N4). unfold zsrep, zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni0 & ai0 & no0 & ao0 & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 (off >= 36 \/ (12 <= off /\ off + Z.of_nat (cells_size cs) <= 24)) ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2 O3. eapply rw_cells_agree; [exact H|]. intros x Hx. apply AGS; [lia|].
    unfold cur_ivl. lia. }
  split; [apply T; [exact C1| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C2| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C4| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C6| lia| cbn; lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia| cbn; lia]|]. split; [apply T; [exact C8| lia| cbn; lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end;
          first [ assumption | apply T; [exact D5| lia| cbn; lia| cbn; lia] ]|].
  exact R.
Qed.

(** srep_at across agreement on the five blocks, given the z_stream in the new memory *)
(** r15: the z_stream's 112 bytes stay writable when only its four cursor cells change and the new memory holds
    them (the padding is outside [cur_ivl]) *)
Lemma wr_at_strm_cur : forall (m m' : mem) pv ni ai no ao, wr_at psegs m pv 112 ->
  (forall x, pv <= x < pv + 112 -> ~ cur_ivl pv x -> m' (wa x) = m (wa x)) ->
  zs_cur m' pv ni ai no ao -> wr_at psegs m' pv 112.
Proof.
  intros m m' pv ni ai no ao (H0 & H1 & H) AG (C1 & C2 & C3 & C4).
  destruct C1 as [_ (_ & _ & W1)]. destruct C2 as [_ (_ & _ & W2)].
  destruct C3 as [_ (_ & _ & W3)]. destruct C4 as [_ (_ & _ & W4)].
  cbn [cells_size csize Nat.add] in W1, W2, W3, W4.
  split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (KEEP : ~ cur_ivl pv (pv + i) -> wview psegs m' (wa (pv + i)) <> None).
  { intros Hc. pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (pv + i)) by first [exact Hc | clear - Hi; lia]. exact W. }
  destruct (Z_lt_le_dec i 8) as [L1|L1].
  { specialize (W1 i ltac:(lia)). replace (pv + 0 + i) with (pv + i) in W1 by lia. exact W1. }
  destruct (Z_lt_le_dec i 12) as [L2|L2].
  { specialize (W2 (i - 8) ltac:(lia)). replace (pv + 8 + (i - 8)) with (pv + i) in W2 by lia. exact W2. }
  destruct (Z_lt_le_dec i 24) as [L3|L3]; [apply KEEP; unfold cur_ivl; clear - L2 L3; lia|].
  destruct (Z_lt_le_dec i 32) as [L4|L4].
  { specialize (W3 (i - 24) ltac:(lia)). replace (pv + 24 + (i - 24)) with (pv + i) in W3 by lia. exact W3. }
  destruct (Z_lt_le_dec i 36) as [L5|L5].
  { specialize (W4 (i - 32) ltac:(lia)). replace (pv + 32 + (i - 32)) with (pv + i) in W4 by lia. exact W4. }
  apply KEEP. unfold cur_ivl. clear - L5. lia.
Qed.

Lemma srep_at_frame_gen : forall (m m' : mem) L HA pv z ds S p gh,
  srep_at m L HA pv z ds S p gh ->
  (forall a, LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  zsrep m' pv S z ->
  wr_at psegs m' pv 112 ->   (* r15 *)
  srep_at m' L HA pv z ds S p gh.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdLawsU ()) [] "#,}dp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;S19Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q19g003;O1!sD%g004IS1>Q19Q1>!s<'Q1>g004gg006:!s3%7[!s-%8eS1?f9f7f6f5f4f3f2f1f0O9!sE%:3f9g00;CS1@f5O1f0O3g00<PS1AQ1;f;g00<jS1Bf1O1O1f<Q!s1'O3!tJ%i201apB1120g00=if:f7f4f6O4g00?8S1Cg00@:S1Df;f8g00ABS1E!vZ2A`S1FQ1FQ!v`'G!t1$!s$$S1H!sr$BES1Ig00B`S1JQ!si,F!s%72!s+-!s/+3!sw'K!s/'L!t5,!s$/S1M!t/=!s;+!sc<Nf=f9f6f8O6Q1IQ1A!w2%D2S1O!w'$9O3Q!uB$E9S1Pg00EUS1Qf6O2!sV/F3S1Rf6!tX$!yc$SO2Q1Q!sb'FSS1Tg00FoS1Uf6g00GLS1V!u/'!vg&W!s6$KO1S1XO2S1YO2Q1VQ!s>&!zV$ZO2S1[!tJ$g00GiS1\f:g00I;S1]f7O1f4!tB'JVS1^f=f6f5g00KeS1_f7f4O2O4!sG%MAS1`!sG$7!sZ'NOS1af7O1!s5%OgS1b!s5,Q8S1c!s5,RFS1d!s5,SVS1ef=f5!su,TeS1f!s91V2S1g!s91W?S1h!s91XLS1ig00Y`S1jf;!{x%O5!sC%[2S1kf=!s;&!uC&\?S1l!x8$5f7!zB$]OS1m!sK&3O2!s$EQ1?f=f<f;f:f9f8!sa&9f3Q1JQ1MQ1Nf?f;f8f:!yB-Q1Of8O1f<!u1$Q1PQ1Qf9!y3-Q1Rf9Q!x~/Q1TQ1Uf9Q!xO%!x<%Q1\f=Q1]f:O1!u~&Q1^f@f9f8Q1_f:f7!x$&Q1`!s=$:!sK&af:!wI$Q1b!s0+c!s0+d!s0+ef@!u2$!s\%f!s40g!s40h!s40iQ1jf>!v2%!wI$Q1kf@!s6&!t_%lf<!vP$:O4Q1m!sA&!w:J!vf-9O1f=!vf/:!vf2:!vf7:!vf4>Q1]f;O1f8!vf+Af:f9Q1_f;f8!vf-Af:f;!vf+;!vf+!s0'c!s0+d!s0+efAf9!s\+f!s40g!s40h!s40!vf$?!yt%!vf+A!s6&!vf'=!v[$;!vf%!sA%!vfFQ1?fAf@f?f>!{$,O9f0!vz,;O1f?!vz/=!vz2=!vz7=!vz4AQ1]f>O1!uM+^fDf=f<Q1_f>f;!vz-Df=f>!vz+>!vz+!s0'c!s0+d!s0+efDf<!s\+f!s40g!s40h!s40!vz$B!ut%!vz+D!s6&!vz'@!v:$>!vz%!sA%!vzH!vP'>!vP2>!vP7>!vP4BQ1]f?!#3%,^fEf>f=Q1_f?f<!vP-Ef>!wj+af?!vP+!s0'c!s0+d!s0+efEf=!s\+f!s40g!s40h!s40!vP$C!yH%!vP+E!s6&!vP'A!vE$?!vP%!sA%!vPDQ1?fEfDfCfB!zR,!zJ%!vd$@!vd2A!vd7A!vd4EQ1]fB!{'-^fHfAf@Q1_fBf?!vd-HfAfB!vd+B!vd+!s0'c!s0+d!s0+efHf@!s\+f!s40g!s40h!s40!vd$F!u`%!vd+H!s6&!vd'D!u~$B!vd%!sA%!vdF!vA-B!vA7B!vA4FQ1]fCO1f@!vA+IfBfAQ1_fCf@!vA-IfBfC!vA+C!vA+!s0'c!s0+d!s0+efIfA!s\+f!s40g!s40h!s40!vA$G!x}%!vA+I!s6&!vA'E!v6$C!vA%!sA%!vABQ1?fIfHfGfF!z,,!#5I-RfD!vU7E!vU4IQ1]fFO1!u$+^fLfEfDQ1_fFfC!vU-LfEfF!vU+F!vU+!s0'c!s0+d!s0+efLfD!s\+f!s40g!s40h!s40!vU$J!uS%!vU+L!s6&!vU'H!uq$F!vU%!sA%!vUD!v#'F!v#4JQ1]fGO1fD!v#+MfFfEQ1_fGfD!v#-MfFfG!v#+G!v#+!s0'c!s0+d!s0+efMfE!s\+f!s40g!s40h!s40!v#$K!xV%!v#+M!s6&!v#'I!ut$G!v#%!sA%!v#@Q1?fMfLfKfJ!y\,!yT%!v;$H!v;4MQ1]fJO1!tf+^fPfIfHQ1_fJfG!v;-PfIfJ!v;+J!v;+!s0'c!s0+d!s0+efPfH!s\+f!s40g!s40h!s40!v;$N!u;%!v;+P!s6&!v;'L!uY$J!v;%!sA%!v;B!uh$NQ1]fKO1fH!uh+QfJfIQ1_fKfH!uh-QfJfK!uh+K!uh+!s0'c!s0+d!s0+efQfI!s\+f!s40g!s40h!s40!uh$O!x#%!uh+Q!s6&!uh'M!u]$K!uh%!sA%!uh>Q1?fQfPfOfN!y',!x{%\fPQ1]fMO1!w9+^fTfMfLQ1_fNfK!u|-TfMfN!u|+N!u|+!s0'c!s0+d!s0+efTfL!s\+f!s40g!s40h!s40!u|$R!t~%!u|+T!s6&!u|'P!uD$N!u|%!sA%!u|@!uS$UfNfMQ1_fOfL!uS-UfNfO!uS+O!uS+!s0'c!s0+d!s0+efUfM!s\+f!s40g!s40h!s40!uS$S!wU%!uS+U!s6&!uS'Q!uH$O!uS%!sA%!uS<Q1?fUfTfSfR!xW,!xO%^fWfPfOQ1_fQfN!ug-XfQfR!ug+R!ug+!s0'c!s0+d!s0+efXfP!s\+f!s40g!s40h!s40!ug$V!tk%!ug+X!s6&!ug'T!u1$R!ug%!sA%!ug>!u:$YfRfS!u:+S!u:+!s0'c!s0+d!s0+efYfQ!s\+f!s40g!s40h!s40!u:$W!w%%!u:+Y!s6&!u:'U!u/$S!u:%!sA%!u::Q1?fYfXfWfV!x%,!wy%`f[fTfU!uN+V!uN+!s0'c!s0+d!s0+ef\fTfV!uN+!s4/g!s40h!s40!uN$Z!tT%!uN+\!s6&!uN'X!tr$V!uN%!sA%!uN<!u&$W!u&+!s0'c!s0+d!s0+ef]fUfW!u&+!s4/g!s40h!s40!u&$[!vZ%!u&+]!s6&!u&'Y!tw$W!u&%!sA%!u&8Q1?f]f\f[fZ!wX,!wP%afY!u>+Z!u>+!s0'd!s0+ef`fXfZ!u>+!s4/g!s40h!s40!u>$^!tF%!u>+`!s6&!u>'\!td$Z!u>%!sA%!u>:!tv$[!tv+!s0'd!s0+efafYf[!tv+!s4/g!s40h!s40!tv$_!v@%!tv+a!s6&!tv']!tk$[!tv%!sA%!tv6Q1?faf`f_f^!w<,!w4%bf]!u2+^!u2+!s0'efdf\f^!u2+!s4/g!s40h!s40!u2$b!t<%!u2+d!s6&!u2'`!tZ$^!u2%!sA%3!w$:cf_!tj+!s0'efef]f_!tj+!s4/g!s40h!s40!tj$c!v&%!tj+e!s6&!tj'a!t_$_!tj%!sA%3!vt7efdfcfb!v|,!vt%cfa!t~+b!t~+hf`fb!t~+!s4/g!s40h!s40!t~$f!t2%!t~+h!s6&!t~'d!tP$b!t~%!sA%3!vh8dfc!t^+ifafc!t^+!s4/g!s40h!s40!t^$g!ul%!t^+i!s6&!t^'e!tS$c!t^%!sA%3!v\5ifhfgff!vd,!v\%dfe!tr+lfdff!tr+!s4/g!s40h!s40!tr$j!t$%!tr+l!s6&!tr'h!tF$f!tr%!sA%3!vP6efmfefg!tR+!s4/g!s40h!s40!tR$k!uV%!tR+m!s6&!tR'i!tG$g!tR%!sA%3!vD3mflfkfj!vL,!vD%efofgfi!tf+pfhfj!tf+!s4/h!s40!tf$n!sv%!tf+p!s6&!tf'l!t<$j!tf%!sA%3!v84ffqfifk!tB+!s4/h!s40!tB$o!u<%!tB+q!s6&!tB'!t7%k!tB%!sA%3!v$1qfpfofn!v0,!v$%ffsfkfm!tV+tflfn!tV+!s4/!tV$r!sh%!tV+t!s6&!tV'p!t-$n!tV%!sA%3!up2gfufmfo!t2+!s4/!t2$s!tv%!t2+u!s6&!t2'q!t#$o!t2%!sA%3!u`/uftfsfr!uh,!u`%gfwfofq!tF+xfpfr!tF/v!sZ%!tF+x!s6&!tF't!sx$r!tF%!sA%3!uP0hfyfqfs!sz/w!tX%!sz+y!s6&!sz'u!so$s!sz%!sA%3!u@,yfxfwfv!uH,!u@%hf{fsfu!t6/z!sL%!t6+|!s6&!t6'x!sj$v!t6%!sA%3!u0-!sj${!t:%!sj+}!s6&!sj'y!s_$w!sj%!sA%3!tx'}f|f{fz!u$,!tx%!s~$}!s<%!s~'p+01A!sQ%!t%+|!sI$z!t%%!sA%3!tk+!sX$B!t,%!sX+}!sM${!sX%!sA%3!tY$!sS$!t2$p+01@f~!tj,!tb%!su$D!s<%!su'!tb%}f|f~!sx%!s\$!sx%!sF'Bf~f}!sz$!sI$!t++O3!tD&Fp+01E!t+$p+01C!tX6!tP%l!sJ+!s@%!sO$!s{+!s^-O3f9!vc%p+01H!t%2!vo$g00^]S1n!sJ&Ig00`2S1op+01EO1!sY$g00aOS1p!sW'b[S1q!sW-cnS1r!sW&g00eMS1s!t5$!s5$fVS1t!#|B$giS1u!sO&O2!x?&!sp/iDS1v!sp,jaS1w!sp,khS1xQ1WQ!sv'lES1y!sv,!sx7m^S1z!sx,o;S1{!sx&Q!ss010BS1|!ss@11[S1}!ss+13?S1~!ss+!sm&4MS20!uZ-g015mS2!vh$I!s>%!#6V-p+01Kp+01J!sG+!wn$Gp!y$6!xm%!wr'KQ!wm%G!wm%FQ!wh&!u&,LQ!w^%HO1Q!wY%F!tx'Q!wO%H!wO6LQ!wJ%!s\$w!s\+!vK,Q!w;%H!vF8LQ!w6%!sd${!sd8|!sd@}!sd+~!u$1!vu%!u$'!vp%L!s9%!#8p0!ss'M!uu&I!uu+G!uu2I!uu6M!uu&I!uu+G!uu8I!u78M!uu&I!uu+G!uu8!sd<}!sd+~!u$1!uu%I!uu0M!s9%!ye1Op+01N!sE+!vA$!yy8!ye%!tJ'O!vL&K!vL+I!vL2K!vL6P!vL&L!vL+J!vL8L!uf8P!vL&L!vL+J!vL8!sd<}!sd+~!sd+!vL-L!vL0P!s9%!yA7Q!u=&M!u=+K!u=8M!tW8Q!u=&M!u=+K!u=8!sd<}!sd+~!sd+!u=-M!u=0Q!s9%!xa/Sp+01R!sC+!u_$!xu8!xa1S!ul&O!ul+M!ul8O!u-8T!ul&P!ul+N!ul8P!sd;}!sd+~!sd+!ul-P!ul0T!s9%!x%5U!tU&Q!tU+O!tU8Q!tU8U!tU&Q!tU+O!tU2Q!tU0U!s9%!wA,Wp+01V!sA+!tu$!wU8!wA1W!u+&S!u++Q!u+8S!u+8X!u+&T!u++R!u+2T!u+0X!s9%!vY3Y!sm&U!sm+S!sm2U!sm0Y!s9%!uq'[p+01Z!s?+!t3$!v,8!uq1[!tD&W!tD+U!tD2W!tD0\!t'$O2!v3$IQ!sz%Yf0O2Q1Pf0Q!t8%YQ1p!y4%S22!tS$f1g017<p+01_!#;q%[!#;q$ZQ1pf1Q!#Ap$[O1fCg018L!s4'0O9O2i212HxpB0121i221!s1%!tS$22Q1AQ1;p+01`!$B1'p+01a!$B?3pB1!s\$9Q1=O1!u9$>g019_!sU$!$CU%4S23Q1=!s|$!sO%f4g01:oS24Q1=f0O2O3g01;QS25Q1=!u2+`!$CP-31b!t<$3S26!vJ+f4!vG/f4f!#I,%S27!vz$!vC$;hp+01e!$E;%!t''aO1f3f2!v,%!v#%!uz%i243Hin!s3$4i251G!s1$5i261!s<%6i273ptr!s3$7i282ob!s2$8!v$1Q23Q!t{%27!vr,f!vr0g!vr:!s2+!s8'6!s+$7!s+$8g01=9S28!vr&28O1!#:~%\O1Q24Q28f0O2S29O3S2:g01>Fp+01]!wW$3i291E!u$$9!s+$3Q28Q2:Q25Q28!v@+]!tb2!sL$!t?/v!sL&Q!t5%;g01?!|5$^!t5%!t04;!t02^!t0Cz!sL&!t0&<g01@kp+01_!t0:<!t02_!t0C}!sL&!t0&=g01B>!z;$!t0:=!t02`!t03fP!#M\%e!t%$!u8$!vG%!#Me$CQ!#Fn$f!sE$Q1p!s>3!#@-%^O!#@-0`O1!#rN'!sR-w!sR+!#:w3!sX%!sZ6{!sZ8|!sZ@~!tb1!#4y$!tb+!sO-O!sO+HO4O!#?u'?!uj+!v6$dp+01cp+01bp+01a!st$p!vO+!#6R$!s|'!}w$a!vI5i!vI&a!vI2c!vI6i!vI&a!vI8c!um8i!vI&a!vI8!sZ<~!tb1!vI%c!vI3i!vI&a!vI4!st-j!uX&b!uX2d!uX6j!uX&b!uX8d!t|8j!uX&b!uX8!sZ<~!tb1!uX%d!uX3j!uX&b!uX0!xy&jp+01ip!xL'gp!y5;!xy1l!v/&d!v/2f!v/6m!v/&e!v/8g!uS8m!v/&e!v/8!sZ<~!sZ+!v/-g!v/3m!v/&e!v/2!sr-n!u&&f!u&8h!tN8n!u&&f!u&8!sZ<~!sZ+!u&-h!u&3n!u&&f!u&-!x1&n!uJ$p+0!#ZR$kp!xE;!x1020!uY&h!uY8j!t}72!#Du&i!uY8k!sZ;~!sZ+!uY-k!uY221!uY&i!uY0!sp-2!tL&j!tL8l!tL82!tL&j!tL2l!tL32!tL&j!tL+!v}%22!tj$!vP$p+0!#Ci$!w98!v}14!t{&l!t{8n!t{85!t{&m!t{2o!t{35!t{&m!t{-!sn-6!sn&n!sn120!sn36!sn&n!sn&!ui&6!t2$!u<$p+023!u}<!ui18!tE%20!tE22!tE39!tE%21!tE&fA!sB,:!t@$!#9[+TQ1Q!tX$!uZ&T!#HY$24Q1pO!$;r&>!sQ+!#BN$>!#Eb%pO2O2S2?g01CQS2@!#D,$g01CjS2A!t@&=Q1B!s{&6f1O2O1O3g01DgS2BQ1:O1S2CO3!$dw&i2:1ipB112:!y9+;!u/+9!u~$p+027p!vg6!vN%!uI'6!uI27!uI12?Q!u$'Q!t{+@!t{,9!t{'Q!tn/!ti,!t$-8!t$FA!t$,:!t$>!ui&!s'$>p+02=p+02<p!u};!ui+!t$%!tWFD!tW,=!tW>fF!yK,C!#:,$2;O!#:,/2=!#:,,TQ1Q!sM&<O1!v?-!s;,!sb0>!}Y%!yx/!yn+!sM-?!~$&2!u@6F!u@%!t/&>O1!wxB!vs$!uG%p+02Bp+02Ap+02@p!w96!yc,!t/,!uM5?!uM2A!uMIBO1O2S2D!uP:I!uP0A!uPD!tb1@O1Q2D!tSEC!vz>J!tP0B!tP@!vx&Hp+02Gp+02Fp+02Ep!w4;!zr,!t,,!tg0D!vcIF!u6>M!u60E!u6@fK!{Q,L!#=M$2DO!#=M5!t@+!{Y/w!t/&!wN0!s;'!sj6G!u++!uU7!sU4!#k&&!u]9O!u]'w!t%&!{iGM!u_$p+02Kp+02Jp+02Ip!x06!{i/!t/'!u]5H!u]8J!u]Q!#hf$2S2E!u`:R!u`0J!{yM!sV$IO1Q2E!t[KL!w:@S!tX0K!|%GQp+02Pp+02Op+02Np!wL;!|%/!t,'!to6M!v{QO!uF@V!uF0N!|9AP!|9,U!#Ba$2M!#Ba6!tB+!|9/{!t/&!wf0!s;'!sj6P!u]L!sU$Q!u]@X!u]'{!t%&!|9GV!u_$p+02Tp+02Sp+02Rp!x@6!|9/!t/'!u]5!#gF72S!u]QT!|9'F!u`:[!u`0S!|9M!sV$RO1Q2F!t[KU!w:@\!tX0T!|9GZp+02Yp+02Xp+02Wp!wL;!|9/!t,'!to6V!v{QX!uF@_!uF0W!|9AU!|9,^!#I1%V!#I11!t<%!|1/~!t#&!w^0!s;'!sb0Y!tx%!#;k<!sM%Z!uv+!uE5a!uE'~!sw&!{yG_!uG$p+02]p+02\p+02[p!x$6!{y/!t/'!uM5Z!uM2\!uMI]O1O2S2G!uP:d!uP0\!{iM!sV$[O1Q2G!tSE^!vz>e!tP0]!{aGcp+02bp+02ap+02`p!w4;!{a/!t,'!tg0_!vcIa!vc%H!u9:h!u90`!u9@g01EIS2I!%&4'p+02f!uL+!uB$b!%&@0!tw&!sJ$O3S2J!sC$P!#N|%`O2S2K!sV-R!s<$!$ll+S2L!w~+!sA&!$f\&S2M!sA$!vL$dQ1]!uc&p!wz$3S2N!sE$^!tr+!w1%Q1!w4$!wC$^O2S2OO4S2P!sR$`!sR1aO3S2Q!s@$a!t'&!s3$b!s3/c!s3/d!s3/e!st+_!st+R!s@$f!s@6S!s@$g!s@6T!s@$h!s@6U!s@$!$8E%2!t>$!yk-O5S2V!sH$k!sb+!sE/4S2W!sE$lp!x00!t-&4S2X!$9`$!s\03S2YO2S2ZO2S2!wM$\O2S2]O2S!vn%_O2S!xG%aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2p+02[Q2IQ2JQ2!uI$S!s4$KQ2ip+02O!s4$LQ2!v&$K!s4$MQ2!vR$G!s4$NQ!u]%C!s4$PQ2eg01E!w\$!vx,`g01G;S2kg01HIQ!#=r$!uk$`O3S2lQ1pp+02?g01IUfwg01JjS2mQ1WQ1XO2S2n!{#%Q1WO2S2o!#5U&XO2!s?'YO!#uL%S2p!s/'q!sN'!s\$rg01KRS2sg01KnS2t!t,%f1O3pB0000i2;2HapB012;S2uQ2rQ2s!si'!wH$v!}Q-;S2wg01LRS2xp+02bQ1Sf[O3S2y!sZ'SO2S2z!s4'!|w$c!s<$!tz,{Q!u]&!xK$|Q!uR,Z!uR,[!sV,}!s/'~!tm&!u=&Z!u=,!u7&30!u71[O2S3!#3b-;S32g01MCS33p!#6X$SO2S34!#4a&>Q1S!~q%35O1S36!s<%!xD$Q1UQ1xQ1Sg01MdS37!s<&!uS$!ub&!s5%S38O2!#u;&S39g01NAS3:!sH/;!u`'!s4$<!#4-&!vS'g!s?&=!v1%3=!vc13>g01NhS3?!sS/@!sz$!u7$2S3A!sz$!s7%!sz$h!sM&BO2Q1TQ3B!sO$!sz,Cg01OOS3D!sS/EQ35!v9&!uh%i!s?&F!vF$!sb'Gg01P5S3H!sI/I!sb,!tP%j!s?&J!s3$!sd,Kg01P[S3Lg01Q7S3M!sS/NeS3OQ3Nf4g01RCS3Pg01R]S3Qg01SCS3R!vf'O2Q3<eO1S3S!vn3k!ss&T!vn&T!sW&S3Uf1!yk$rf9f0f1!$$j%0S3VQ2rQ!yU$!s5$Wf:Q3PQ3QQ!t?&W!#;2$oeS3XO1S3YQ2}f4!sr&?!sr1Z!zW$v!sr'[f@Q!s[%\Q2p!$+2$SdS3]g01TDS3^O1g01U0S3_Q!s3'PS3`Q1>f1O2S3ag01UnS3bQ1>!sE$VLS3cg01W0S3d!s;'W[S3eg01X:S3fQ3fg01XZS3gg01Y:S3hQ!sQ&Q3eQ!sG$Q!sB%^S3i!tc%ZIS3j!x-$!yi$kg01Zlg01[SS3l!s>$3O2S3mO4g01\6S3nO7Q2BQ3fO1Q!t/9Q!t&$Q!sr$\VS3oQ3mO4Q3nO7S3pO8g01]=!s_,gO2S3qg01]_f0f2Q!xl$^QS3rg01_1S3sO2Q1AQ!s6%Qf0f!xu$sO3dg01`=!u3%f1O3O4S3ti2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x!$-h$?S3u!su$P!#i5%!yx%!wX%!#5~-?S3wf0p+0!#3l$bO2i2@7__arith!t#$@i2A7__sat13!s7$Ai2B!s7&2!s7$Bi2C2z!sT%Ci2D!sC&0!s7$Di2E6!s7$9!s6$E!sM'F2H!sH%F!tj%!{a$O2ei2G2H4!s@$Gi2H2H!tD%Hi2I2H!t?%Ii2J2H1!s2$J!sj%i2K1H!s1$K!t5-Di2L!t\&!sT%L!u#%!s+$AQ2nQ2qQ2uQ2wQ2yQ2{Q2|Q2~Q30Q32Q34Q39Q3;Q3>Q3@Q3CQ3EQ3GQ3IQ3KQ!~F$Q3SQ!}L'3VQ3WQ!|i-3ZQ3[Q!|E'Q3]!|-$Q!|6&Q3aQ!{z&Q3c!z<9!zS>g01`\S3x!t$$mg01a?S3y!s4$!{k%WO2S3zQ11Q1KO1O3O3Q3oQ!sI&zQ18O3S3{!{4&!{nJ!t<&!t1'!%Rl/!%Qu6F!%O8,3|!s,%}!%P|%3~!%Q3/40O2O3S41!tt$!tf'O8Q3qQ3!{H%<!s+$=!s+$>!{L&4!#I_$TQ1Uf0!%-g-!s8$1Q40!s8&!{Y043!{Y-ZO!yk%@!y'%!y7-C!yZ%!yf-!s8%F!#HM+k!t0,e!sB$G!s+$!zH%I!s+$!z_&!s+$!zZ0!s+$!zO1!#IM-!#o9&eO;g01abg01bgS44p!#C='Q2kQ2lO5eQ2PeQ2IQ2QQ2dQ1Ig01d4S45!#L@%g!s{,E!ws1K!wB%6!wK'7O2S48!sM$4O1S49g01e8S4:Q4:g01eWS4;!sP%<!sK$F!%Vg35!xD/O1S4=g01f6S4!$>=%gIS4?p!#ND'4@O7Q1IQ!tz=FQ!tm,AO2S4BQ49Q4<Q4=Q!s{'hjS4C!s{-D!s{C!uz/!u7/4!t8'E!u7,F!s/'GO2S4H!tL&!ut0!%[<'S4I!tc+jKS4J!tc-K!u`F!t:+LO2S4M!u`'!s{,klS4N!s{-O!u`F!%\N63|O1S4PO!wq0Q!s/'RO2S4S!u`,4EO1S4T!tT+mMS4U!tT-V!uQF!t'+WO2S4X!uQ'!s{,nlS4Y!s{-Z!x3I2Q!#3P-S4[O2S4\Q1W!wl'6O1S4]!t5'20KS4^!t5-_!t5K!vl+!#4q&!tD/`O2S4a!uK$:!s%$<!s>%b!ze-21hS4c!tI-dO7!x$U!w{1!tP,eO2S4f!sc$3O1!tR$;O1!tM/3AS4g!tM-hO7!#Zf$!s$'!u~8aQ47O2!}&2Q!}z%bO1O2!v^:aQ4A!s^6C!s^FG!s^,!{`&Q!|X%!s^BL!s^6N!s^FR!s^,!zM&Q!{E%!s^BW!s^6Y!s^F[O2!z^&!zV'Q!zQ%!s^B`!t>&!yk,Q!yf%!s^'!s[7eO2!y'<Q!x~%!se&!x{1!#V|$;!sz,i!sz&b!y#>c!u76j!s^&c!y#>d!s^A!y#<!s^B!y#<!s^B!y#<!s^B!y#<!s^B!y#<!s^B!y#<d!y#3!s[-!y#Fd!y#7!tS0k!sv&d!xC>e!u36!s^-!xC<!s^B!xC<!s^B!xC<!s^B!xC<!s^B!xC<!s^B!xC<e!xC3!s[-!xCFe!xC5!tQ8e!~>>f!u1>e!xy>!s^B!xy<!s^B!xy<!s^B!xy<!s^B!xy<!s^B!xy<!s^B!xy<f!xy;e!xyHf!xy5O2O2f0!sw,m!sw&f!xD>g!u46n!s^&g!xD>h!s^A!xD<!s^B!xD<!s^B!xD<!s^B!xD<!s^B!xD<h!xD3!s[-!xDFh!xD5!tQ0o!st&h!wa>i!u16!s^-!wa<!s^B!wa<!s^B!wa<!s^B!wa<!s^B!wa<i!wa3!s[-!waFi!wa3!tO8i!#6x=j!u/>i!}Z>!s^B!xw<!s^B!xw<!s^B!xw<!s^B!xw<!s^B!xw<!s^B!xw<j!xw;i!xwHj!}Z5!#6x131!sw&j!wd>k!u4532!s^&k!wd>l!s^A!wd<!s^B!wd<!s^B!wd<!s^B!wd<l!wd2!s[/!wdFl!}]?33!sr&l!w#>m!u/6!s^-!w#<!s^B!w#<!s^B!w#<!s^B!w#<m!w#3!s[-!w#Fm!w#1!tM8m!#5\=n!u,>m!#5\=!s^B!|v<!s^B!xu<!s^B!xu<!s^B!xu<!s^B!xu<!s^B!xu<n!xu;m!xuHn!|v3!#5\45!sw&n!w+>o!u466!s^&o!w+=30!s^A!w+;!s^C!w+;!s^C!w+;!s^+!s[7!w+E!se'!|{87!sp%30!vE>1!u,6!s^-!vE<!s^B!vE<!s^B!vE<1!vE3!s[-!vEF1!vE/!tK81!#4@<32!u'>1!#4@<!s^C!#4@:!s^C!|:;!s^C!xs<!s^B!xs<!s^B!xs<!s^B!xs<2!xs;1!xsH2!|:1!#4@69!sw&2!vL>3!u46:!s^&3!vL>4!s^A!vL<!s^B!vL<4!vL3!s[-!vLF4!|A<;!sn&4!uc>5!u'6!s^-!uc<!s^B!uc<5!uc3!s[-!ucF5!uc,!tI85!~|>6!u%>5!~|>!s^B!~|<!s^B!~|<!s^B!{V<!s^B!xq<!s^B!xq<!s^B!xq<6!xq;5!xqH6!{V/!~|9=!sw&6!ul>7!u46>!s^&7!ul>8!s^A!ul<8!ul3!s[-!ulF8!{_:?!sl&8!u%>9!u%6!s^-!u%<9!u%3!s[-!u%F!se&!u#:9!}`>:!u#>9!}`>!s^B!}`<!s^B!}`<!s^B!}`<!s^B!zr<!s^B!xo<!s^B!xo<:!xo;9!xoH:!}`EA!sw&:!u4>;!u46B!s^&;!u4><!u43!s[-!u4F<!z}8C!sj&<!tG>=!tG3!s[-!tGF=!uf6!sh'=!|D>>!s^A!|D<!s^B!|D<!s^B!|D<!s^B!|D<!s^B!|D<!s^B!z6<!s^B!xm<>!xm;=!xmH>!|DEE!sw&>!tT>?!tT3F!s[&?!tTH@!se&2I!sh5@!zC$S4i!zF9AO1O2S4j!vY2!sd-AO2S4k!zL9!sd&lO7S4m!sg;GO2S4n!zU9!sg&oO7S4p!sg;LO2S4q!z^9!sg&rO7S4s!sg;RO2S4t!zg9!sg&uO7S4v!sg;WO2S4w!zp9!sg&xO7S4y!sg;[O2S4z!zy9!sg&{O7S4|!sg;`O2S4}!yT9!sg&~O7S50!sd8eO2S51!y]C!sn%52O7S53O2S54O2S55O2S56O2S57O2S58O2S59O2g024[S5:p+03G!t=%!yz0j!tI%1pfMp+01X!$OY0xp!#81$Sf{O3S5;Q!$aE03C!$]`05<!$P-03p!|g%SO2S5=Q!$_h,!ul$!$_h$!$\y$3F!$[<&!t$%!s5'!$\F'5>Q3:!s@,S5?Q!$_P33G!sB&@O2Q1PQ5@!tn2AQ3?!sN/BQ!$_@33H!sB&CO2Q1TQ5C!$_@05DQ3D!sN/!$_;23I!s?$!$_8-5FQ3H!sA,S5G!$_313J!s?$!s0$!s\,HQ3LQ3M!sF,S5IeS5JQ5IQ!$^T33K!sI&K!ur&K!$^T&5L!$T-E3uQ!$X6&Sp+03B!$O[&i2M!$Uw%!$Vq$M!$NH$!$OT,L!$Nl,!$Of-Q!td$!$O^N!$OX5!s+$MS5M!zW05;Q!z&25=Q5>Q5?Q5AQ5BQ5DQ5EQ5FQ5GQ5HQ!vR+!v&H42Q!$R_&!v&$:!$R_/!uwM!~5$KQ40O2S5N!$RbQ!v&<!t%,@Q1pO2S5O!t%%S5P!$Y:2g0261S5Q!$WW%!$YD&!$`Z@Q3o!$Wg%49O2S5R!$XR&!$Vh9!zD&49O2f!$]G$@S5S!wv~!wv3!$\&A!ud@m!ud$!$ZV047O2O3S5T!uoB!$YY$!}{$Tf0!$YX$47O2S5UO2!$Y@$!y\&O!$_C$!yWQ!~3&!y\'!t#$V!yYhg026OS5WQ1TQ4=!$g6$5X!yo%Q1UQ4iQ1xQ49g026iS5Y!sK$!#:3$O2S5ZO2S5[O2g027FS5\Q4<O1S5]O2Q5OO2S5^!xk~!xkox!s+,5Tg027fS5_!s4$Rg028IS5`Q!$ag'4=O2!$`g,!v&&aO3S5bO3S5cO3Q3z!$a|$41!yQN!w;&5UQ5!#G^$O2!yb&0O2S5d!ybg!t2'V!t2-5N!#4>h5^eQ5^eO3O@Q2IQ4mQ59Q!#?X0!#En-l!#4i&fI!#?X$5MQ5PQ!#38~!#38~!#38$A!#38$e!#38VAO2S5f!#38u!t#$g!xSjWQ!#3$/k!y_%!~S-h!~S~!~S{eQ!}mef!|a/!}cpg!}cwheQ5h!}c,pQ58!}c2!#Oj-o!}c+E!}c~!}c~!}c7G!}c%i!}cWGO2S5j!}cv!t#$k!}cl1TQ4I!#=p%l!}n-n!#=p$Q5Y!sF$!#:g&O2S5m!~-1n!~-~!~-{iQ!#=V&Q!#=Q/IO2Q5aO3O3S5o!~OcjQ!vI$!~Ovk!t$/!~OkneQ5n!~O,sQ57!~O2!#ZR-r!~O+A!~O~!~O~!~O7L!~O%p!~OWLO2S5q!~Ov!t#$r!#=4l!~D/qQ!~+3s!~+~!~+{pQ!}ceq!}c|r!}cwseQ5s!}c,vQ56!}c2!#dN-u!}c+=!}c~!}c~!}c7R!}c%t!}cWRO2S5u!}cv!t#$v!#=4oT!#=4%w!}n-t!#=4,T!#=40x!~-1y!~-~!~-{t!#=49T!#=4,z!~OcuQ!vI$!~Ovv!t$/!~OkyeQ5y!~O,yQ55!~O2!#o6-x!~O+9!~O~!~O~!~O7W!~O%{!~OWWO2S5|!~Ov!t#$}!#=4l!~D/wQ!~+3~!~+~!~+{{Q!}ce|!}c|}!}cw~eQ5~!}c,|Q54!}c2!#y2-{!}c+5!}c/!wC3!#kdVz!#kYB2r!#kQ'60!~{~!~{~!~{%[!~{$61!~{W[O2S62!~{v!t#$3!#>Lo]Q1Q!#yg$!#3'%z!%sL%5Y!sC$!#>I,64!#3C/65!#3C~!#3Cx61!#>I%3z!#>I0]!#>I'!#3aa62Q!vF$!#3at63!t$/!#3ai65eQ65!#3a'50Q53!#3a1!$,+-~!#3a'1!#>F~!#>F~!#>F4`!~I%6!~IW`O2S67!~Iv!t#$8!#jbx}!#jb%\Q4bO1!~-+9!~-~!~-{6!#jg$5R!}h^7!v,%49!}ht8!t$/!}hk9eQ69!}h%!}_0!$7#852!}i+0!#>Lq5a!#>LB1!$2E$!#9:&!#>Y+:!#36~!#36~1>Q4e!#36$;!#36VeO2S6<!#36u!t#$=!#36w5!&3N$!yr&5ZO2S6>!#3F%!z#%O1S6?!#3N'@!#3N~!#3Ny;!#Uy&aQ5bO3O3Q5a!#3Y]<Q!v@$!{`+!#3^q=!t,4!#3cj@eQ6@eO3O@O4!s$1i2N2A!&oz$Ni2O2A8!s2$Of1f0O2n211100001012!s/$!%{W%Ki2P2A7!s2$P!sR'0!sR<Q2A6!s2$Q!sRER2A5!s2$R!sRES2A4!s2$S!sRET2A!&r`$T!sREU2A!%v^$U!sREV2A!%qz$V!sR=!$Hn%!%g3%Q48!$-?,!%e$+!sE+!%da-D!sE5H!#po,K!sE5!%be-O!sE5S!#[G,V!sE5!%`x-Z!sE5\!#QH,_!sE5a!#E+,!%^m%!sB+!%^'8!%]l3O2eQ2QeQ2!&3|-!&1T$7!s;$!&4+'!&9<$3!s;$c!s;+ap+01o!s;$!&4<'2`p+01kQ2IQ2RQ2_!#<Q$!&/y%!&SD%_O!#<X4!&Aj%up!%_l'6A!$Lk%!s;0B!sj-6Ap+01gfv!&}\$!&5d$!sD2FfuO5S6C!#6Q/!%u$~!%u$Zp!%sp+p!%r;C6DQ1>Q2>Q!%zP16Ef0!uy%32O1fcO!%qwX!&]8&jO1!#5mN!%qt<!wC~!wC5!wF5g028l!s>$`Q1>f2O2f!#C7'O4S6F!wdD!#;NEmQ!&&'%!%x#%2S6GO3S6HQ!%w^-S6I!xW+6I!xWCi2W4__x!#5x$WS6J!uV&1TQ1U!&,s$S6K!%x#/f2O!%w~4!s+$WS6Lf!&^0/!${5$!yG-_O!&#9$!yGSU!yG,!~$0!&rC%!%xTk!#Fv1!}~~!}~E!#FvEm!#A0GS6M!xB%f0f0!#@t&S6N!~%/!#@|/!w^M!w[,!~-pg029JS6OQ6AQ1QO2g02:1S6PQ1T!s9/QS6Q!s6'O2Q!sF%!y5/b!|5%R!#_%$6QQ!s1&g02:mS6S!sV3c!sV%!#w#%6U!#CX+!uV%!',H&!#H8&YQ6!#w3/O2Q6?O2!sW16TO!$g:&6Ug02;GS6V!tH3d!tH%W!tH&X!tH3b!tH5W!tH@bO1Q6W!#aM$Y!{;1xp+!&?{$f^O3S6Z!$_b+38!~5'S6[!{^13p!&=E+6\!$_X-2i!tD$!$_X$FO!&@3&i!$_N26]!$_N$!&=O&6^!$_N/3JO!&;{$J!$_A06_!$_A$!&=@&6`!$_A/!&<Z$TQ3T!$_406a!$_4$2!&=&%6b!&?I2l!$_436c!$_4$!sA&S6d!&?A2m!$_4&2m!s\,e!$_4'!sF&S6feS6gQ6fQ!&>b4n!sI&h!ue%6h!$_4&6i!#>:{!#3QEk!#96'j!#96+j!#>gDk!#3a&!#hu&f1!s0$!#>u0l!#8f17!{U%mfC!#?$Y!|I-o!sr%n!tE$!#4'eO3i2X1l!uW$Xf0O1Q6QQ!~r&Q5WQ6XQ!|`26ZQ!|=26\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ!y1+!xaK!xd6!#?:-!#SKJ3m!#SK,`Q1>Q6GQ5aO3S6o!#SY/6H!#9OG!#>t&!tr'!#4b&f0!#4Z0f1!$X#,6q!#=H$!#Ry'6K!#:2&!#?+&rf0Q6m!#:;%5O1!y:Z!#6=,m!#6=4n!#6=1!t_,!s\06nO2!ymlY1g!vR$Yf0O1i2Z1sn200112Z00021112X1112Y!sX$ZO@!#N3-!#K?+!#LI26AQ6BO7eQ2R!&9B$SQ2^!#M-1w!sc+WQ4<!|N'yp!#Lg+s!#L|&!s;/t!s`/xQ1WQ6sO2S6up+01cfv!'JL$!#;^$!sO+!sD%BftO5S6v!#B/~!#B/16DQ!#Kg$w!#EF&Z!#Kg\!uE$!#Kg~!#Kg~!#Kg2Q!#KIj!#wC'6GO3O3S6w!#KD1x!#94+x!#94B!#3F&y!#3F-!#3C%Wf!#zr%z!&DE0!sB%!}i&!#KL9{!#9d+y!#KL,!y++V!#KL\!y+'!&q@0!|A$l!#3Q+!#KTj0!|K~!|K4MQ!#J1$w!#J1`!v@,!|Pq6OQ6s!#I?%!#J#$s!#IM+s!#Iz7!w]$!#Iz%|!sS,!s1'S!sQ3!#Iu%}!#HS%~!#9<,wp!#Iu,WQ5YQ6}!#9715]!#92%!sR26}!sG%!#Ix$~Q!#Is/!tF$!#Is$7!#Ay$S71!tF3b!tF/70!tF@!sR,70!sG%S72!#@<~!#@<16kQ!#Ct-y!#Ct+73!#Cta!vJ$!#Ct$74!#Ctl!#Co1}!#Co'71Q!vY~!vY5!#Cou3zQ!#Ca%!$/Y&6w!#CaN75Q!#Ca7WQ!#CM&WO2Q6z!#CH176f0Q73!#3R%!#CHb!{>$m!{j04!#CC2W!{j/!sR,7!'T;%!#4/f72e!yC&Yf0O1!#C@M!#Ay+WQ4<Q6sQ6tO7eQ2S!#C6$TQ2]!#C61{p!#C66|p!#By'77!#C6&!s;/8!s`/!ux%7O2S79p+01_fv!'eR$!#4K$!sO+79f}fsO5S7:!#C3~!#C3:{!#=,&Q!#C3\!uB$!#C3~!#C3y6yQ!#@<-|!#@<,!v5+M!#@<\!v5'!#@<0!yG$!#@<~!#@<~!#@<2{!#@<`!v@,!yYq6OQ77!#@<-!s4+Q!s1'!#@<2!w]$!#@<$7;!sS,;!#@<5!sQ$!#@<$7<!#>t%=!#60,{p!#@<27<!#>t:!sR27<O!#@<+7=!#@<0!tF$!#@<%!&qd%7?!tF3!#@<0>!tF@!#@<,>!sG%S7@!#@<~!#@<@|!#@<,A!#@<a!vJ$!#@<%B!#@<z!xl&Q5WQ7?Q!vY~!vY575Q!#=}$A!};&!#=}b!y#$!#=}0B!#=}:!sR27B!#=}m@!#=}Z!#<h+WQ4<Q77Q78O7eQ2T!#=}$UQ2\!#=}1~p!#Zr92H!#=u%!':W-7C!sX-2Hp+01[fv!'{4$!}y%!sD-fyfrO5S7D!#=j~!#=j:~!#:[&H!#=j\!uB$!#=j~!#=jzJQ!#{N,!x-$!#=j&!v5+D!#=j\!v5'!t-/!#{N~!#{N~!#{N$!#=b'~!#=b`!v8,!yQq6OQ2H!#=b-!s4+Q!s1'!#=b1!w[%!#=b%E!#=b+E!#=b4!sQ%!#=b%F!#<B%G!#5m,~p!#yo77F!#xM:!sW+7F!#=_+G!#=_/!tC%!#=_%!u8%S7I!tC3!#yj47H!tC@bO1Q7H!#=\$J!#=\~!#=\?!}$%!#=\%K!#=\`!vG%!#=\%L!#=\{F!#=\+IQ!vY~!vY6pQ6rf0Q7K!}5&!#=\b!xw$!#p}47L!#p}?!s\+7L!#=^i!#=ZY!#</'!#=#57CO7eQ2U!#=d$VQ2[p+01W!s4$WQ2ZQ2!'{z,!''n%!+4K2!#r#/6AO4S7M!sF3!#pW,O4S7N!sF3!#Tg,O4S7O!sF3!#>C,O4S7P!sC0!'Q<&Q1!sC$!~X$RO2S7SO2S7TO2g02;aS7Up+!'JG/Q1pfnfwO6Q2IQ7MQ7TQ!sJ/!uL0fjQ6C!sP&NQ7S!sP2!uV-ffQ6v!sP&OQ7R!sP2!u`-fbQ7:!sP&PQ7Q!sP2!uj-f^Q7DO6g02=4!$,x%cQ1>!u|,gf0!ut$i2[1z!y<$!'Zm$!'TQ0SO6!$M2+Q2W!xd%XQ2Yp!+Pw'!$MY2!s$9!'X<%!vf$ep+02dp+!'XK>O9ei2\2_H!tj$\i2]3WB!$Jw$]!$Jw'0!$Jn%!$KK3^3WB!s3%^!$KL1!sS0!|P%!t-%_3WH!t-%_!sY?!t-%`3WH!s3%`!t-Ka3WP!t-%a!t-Eb3WP!s3%b!t-Kc3WW!t-%c!v>Ed3WW!s3%d!t-Ke3WS!t-%e!t-Ef3WS!s3%f!t-Ci2g2WZ!sR$gi2h2WB!s2$h!t3Ei2W!y4%i!sREj2WP!s2$j!sREk2WW!s2$k!woEl2WS!s2$l!u^Em2I!#7>$mi2n2I!#7z$ni2o2IP!s2$oi2p2IW!s2$pi2q3AG!#9p$qi2r3AGT!s3$r!wX's2G!vJ%s!uJEt2G!vJ%t!sREu2G!vJ%u!sREv2G!vJ%v!vJEw2G!vJ%w!vJEx3DIv!sS$xi2y3APt!s3$y!t`Ez3WR!+Q%$z!sSE{3BL!{H%{!sSE|2P!w6%|!sRE}2HD!s2$}!sRE~2PA!s2$~!sRD302W!sR$30!sRE13DB8!sS$1!sSE22D!};$32!sRE32RG!sR$3!xcD342TL!sR$4!sRE52AR!sR$5!sRE62SC!sR$6!sRE72G!uR%7!sRE82S!|7$38!sRE92S!v~%9!sRE:2!#5g$3:!sRE;5PSTRM!sU$;!sUE<2Z!|f$3<!sR'1!sR4i3=3WZm!sM$=i3>3ZS!s3%>i3?2A!x=%?i3@3SA!|y$3@i3A2gh!s2$Ai3B1p!s1$Bi3C1!t=%Ci3D2ds!s2$!{S%[i3E2p!}n$3Ei3F2H!zk%Fi3G1!xu%Gi3H2m'!s2$Hi3I1!tU%Io").
Qed.

(** LibRepU's srep_def_frame, for r10's exact form (r11: srep_def0) *)
Theorem srep_def0_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  srep_def0 m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (S & p & gh & SAt) AG. exists S, p, gh.
  pose proof SAt as SA0. destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (srep_at_frame_gen m m' L HA pv z ds S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (zsrep_agree m m' pv S z ZS). intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. eapply wr_at_agree; [exact WZ|]. intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

(** the cursor law (                   ): a live stream's four cursor cells *)
Theorem srep_def0_cur_ok : forall (m : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds -> exists ni ai no ao : word, zs_cur m pv ni ai no ao.
Proof.
  intros m L HA pv z ds (S & p & gh & ZS & _). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
  exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))).
Qed.

(** and its frame law: agreement on the z_stream but its cursor bytes and on the five blocks, plus cursor cells in the new
    memory *)
Theorem srep_def0_cur_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ cur_ivl pv a) \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, zs_cur m' pv ni ai no ao) ->
  srep_def0 m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (S & p & gh & SAt) AG (ni & ai & no & ao & CUR). exists S, p, gh.
  pose proof SAt as SA0. destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (srep_at_frame_gen m m' L HA pv z ds S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (zsrep_cur m m' pv S z ni ai no ao ZS); [|exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. apply (wr_at_strm_cur m m' pv ni ai no ao WZ); [| exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

(* ===================================================================== *)
(** ** the id-map law *)

Theorem srep_def0_map_ok : forall (m : mem) L L' HA pv z ds,
  srep_def0 m L HA pv z ds -> (forall b, In b (LibInvD.def_blks ds) -> L' b = L b) -> srep_def0 m L' HA pv z ds.
Proof.
  intros m L L' HA pv z ds (S & p & gh & SAt) EQ. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct BLK as ((blk & LB & E1 & R1) & (bw & EW & GW) & (bp & EP & GP) & (bh & EH & GH) & (bb & EB & GB) & BO).
  assert (MV : forall b ptr n, In b (LibInvD.def_blks ds) -> grant_at L b ptr n -> grant_at L' b ptr n).
  { intros b ptr n Hin (blk' & LB' & E' & R'). exists blk'. rewrite (EQ b Hin). exact (conj LB' (conj E' R')). }
  unfold srep_at, srep_at_hz. repeat match goal with |- _ /\ _ => split end; try assumption.
  unfold dsk_blocks, dsk_blocks_hz. repeat match goal with |- _ /\ _ => split end.
  - apply MV; [apply in_def_self|]. exists blk. exact (conj LB (conj E1 R1)).
  - exists bw. split; [exact EW|]. apply MV; [exact (in_def_win ds bw EW)| exact GW].
  - exists bp. split; [exact EP|]. apply MV; [exact (in_def_prev ds bp EP)| exact GP].
  - exists bh. split; [exact EH|]. apply MV; [exact (in_def_head ds bh EH)| exact GH].
  - exists bb. split; [exact EB|]. apply MV; [exact (in_def_pend ds bb EB)| exact GB].
  - (* r14b *) intros b blk' Hin Lb. rewrite (EQ b Hin) in Lb. exact (BO b blk' Hin Lb).
Qed.

(* ===================================================================== *)
(** ** r11: the same laws for srep_def's twin form. The twin has the model state's block ids (ZdTwinU.DEQs_def_blks),
    so each law is its srep_def0 version at the twin. *)

Theorem srep_def_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def m L HA pv z ds ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (ds2 & DQ & S0 & R4) AG. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_frame_ok m m' L HA pv z ds2 S0). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact AG.
Qed.

Theorem srep_def_cur_ok : forall (m : mem) L HA pv z ds,
  srep_def m L HA pv z ds -> exists ni ai no ao : word, zs_cur m pv ni ai no ao.
Proof. intros m L HA pv z ds (ds2 & _ & S0 & _). exact (srep_def0_cur_ok m L HA pv z ds2 S0). Qed.

Theorem srep_def_cur_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ cur_ivl pv a) \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, zs_cur m' pv ni ai no ao) ->
  srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (ds2 & DQ & S0 & R4) AG CUR. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_cur_frame_ok m m' L HA pv z ds2 S0); [| exact CUR]. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact AG.
Qed.

Theorem srep_def_map_ok : forall (m : mem) L L' HA pv z ds,
  srep_def m L HA pv z ds -> (forall b, In b (LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
Proof.
  intros m L L' HA pv z ds (ds2 & DQ & S0 & R4) EQ. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_map_ok m L L' HA pv z ds2 S0). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact EQ.
Qed.
