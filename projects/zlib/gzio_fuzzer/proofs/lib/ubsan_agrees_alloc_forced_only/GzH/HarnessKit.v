(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness MuslSeal HarnessPro HarnessDefs.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessKit () := KReplay.lz_vm "#$;?I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00C!s~l;GzContracts<zrd_keep_law!t1j3Lib5Image5psegs!u0|i!u0tGzH;HarnessDefs6hworld!v6oFrame5munchK!y`A2!z$=prod!|@/!sF81C56Stdlib6ZArith6BinInt1Z3addC!}H@;bv_unsigned!}O>Z03!}&G1!u`B1!w#uwmono!s}n3Mem7mem_inv!s}n4Step8rw_cellsI!u}nCells4cell00K!s~y1!s~z5!yE<3nat!#85-!sE71!|E25Logic3and!#6Bz5owne!|_B7Z_to_bv!tPy3gzf!t$y7mode_ok!t+y6api!t'm!#7d4!|d$!~dr8bytes_at!v1m5GzRel8gz_!t&$!{#,5Lists7ListDef6Forall00!#8#;2le!#7T?!#8a<2lt!s`@2!udm!#@e&zlen!#:A<pow!~#82eq!uw>6modulo!s`:x00C!#3B;app!zFoGzio!zJ&9GZIO_NAMEC!xH:3mapI!#5+?!u/=6length!wfm9GzEnvLaws8env_laws!t'w;law_!#<@p!t-07law_stk!t&w=!t&%ack_sep!wAxlaw_perm!u5|own_write!u5}ush!xH|po!w>x?law_frame_local!t2w>!t2,refl!u=~ame_trans!u=~ame_!#H;m!u=;above!u=|client!~'{@!t1-!}%o3Lib7SysStep=stk_lo_nonnegK!u<l!#Fg/gz_fn08!#Fi@D!#PJ,_in_range!sYA:bv_modulu!#C4n6MState<!t[+litC4!#>x%9micromega;ZifyClasses7rew_iff!#?G;4of_N!skB9and_morph!sOB6eq_iffK!#@v:1!sfB5mkrelC!se78iff!#3d$!tQBmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#_E=N!#Ca>of_nat!ud87iff_sym!sc34Znat5Nat2Z7inj!xH7!sI-9is!|M&!tS<>pow_po!sN'!#E>74True!u?>:pow!t6'!vN59SatDivModCZ_mod!sP&!t?9!#D4+:comparison!tI>7!sL%eI!tF5:ZM!wy,!s\$!}3$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#aL<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#[d<!v>%!uvG3!sj<!#m:&2!tWE7!sIE3!ulI5!y$<8B!u%&!sH6!|5-CZ!sT$Checker_sou!y]?bool!#h'>!sF$1!t@A=!t@0!sR6!|M&4fin!#j}t?stk_of_!#e-&!t/t3!#Pfl!#d'+:!tz$_size!#;'76eq_ind!sB23Nat3mulC:!t]iGzH:!#W^%Kit3KitB!tf,_map_C8k!vot9stk_merge!{yI1!u|,7!#BT&MorphismsNReflexive_partial_app!#Bp$ism!sa?:respectfu!#B5,7Program6Basics4flip!sD=implI4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!#[2/!tp5@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'38symmetr!sQF<eq_S!sT%ic!#Gz8!}7%_r!{et<munch_weaken!t+t7outsid!#3\83not!#KG73an!#y:>7div_mod!#f@<mul!sC=div!sC<=mod_pos_bound!#:#;!#Fq-2!u98!#HX$!#yTn9LiaTuning9zify_done!#?7E7!#JG75False!#tDk!x_,6sub_f!#Wqm!#n_$5fp_of!#jz8or!#jz>s!#:U3!sC-fst!#:[|8gzf_kee!#lJmP6GzCall;!}k%keeps!t+u>!}k&_one_of!#Ay'!#mO$4List;!#rn$_impl!zCF6!y~tB!#ua&!#bC$port!t2t=disjoint_from!u}7:!#og$_map!uXu!#Dq&!uX,!#ZL9x!#ZLC;!#\J%_rev!sQB8or!#@=$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma zlen_cons1 : forall {A} (x : A) l, zlen (x :: l) = zlen l + 1.
Proof. intros. unfold zlen. cbn [length]. lia. Qed.

(** A branch on literal registers: the arm not taken is refuted by computation. *)
Ltac br_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) =>
      let K := fresh "K" in if_cases K; try (exfalso; vm_compute in K; discriminate K)
  | _ => idtac
  end.

Lemma zxb_wz : forall b, 0 <= b < 256 -> zxb (Z_to_bv 8 b) = Z_to_bv 64 b.
Proof. intros b Hb. apply bv_eq. rewrite zxb_byte by lia. rewrite unsigned_lit by lia. reflexivity. Qed.

Lemma gzw_small : forall v, 0 <= v < 2 ^ 64 -> gzw v = Z_to_bv 64 v.
Proof. intros v Hv. unfold gzw. rewrite Z.mod_small by lia. reflexivity. Qed.

(** The same for a cell of [C] bytes (case 2's, [sz * nitems] rounded up to 16). *)
Lemma cell_vla_bytes_gen : forall (d' : list Z) (msz C : Z) (nn : nat) (jr : list byte),
  1 <= msz <= C -> Z.of_nat nn = (if zlen d' <? msz then zlen d' else msz - 1) -> length jr = (Z.to_nat C - nn)%nat ->
  let J := map bv_unsigned (firstn (Z.to_nat (msz - 1) - nn) jr) in
  firstn (Z.to_nat msz) (upd (gz_bytes (firstn nn d') ++ jr) (Z.to_nat (msz - 1)) (Z_to_bv 8 0))
    = gz_bytes (vla_bytes (vla_peek msz d') J)
  /\ vla_bytes (vla_peek msz d') J = firstn nn d' ++ J ++ [0].
Proof.
  intros d' msz C nn jr Hm Hnn Hjr J.
  assert (Hle : (nn <= length d')%nat /\ (nn <= Z.to_nat (msz - 1))%nat).
  { unfold zlen in Hnn. destruct (Z.ltb_spec (Z.of_nat (length d')) msz); lia. }
  assert (HJ : length J = (Z.to_nat (msz - 1) - nn)%nat).
  { subst J. rewrite length_map, length_firstn. lia. }
  assert (HV : vla_bytes (vla_peek msz d') J = firstn nn d' ++ J ++ [0]).
  { unfold vla_bytes, vla_peek. cbn [v_size v_copy].
    replace (Z.to_nat (if msz <=? zlen d' then msz - 1 else zlen d')) with nn
      by (unfold zlen in *; destruct (Z.leb_spec msz (Z.of_nat (length d'))), (Z.ltb_spec (Z.of_nat (length d')) msz);
          lia).
    replace (1 <=? msz) with true by (symmetry; apply Z.leb_le; lia).
    rewrite firstn_app, firstn_all2 by (rewrite length_firstn; lia). rewrite length_firstn.
    replace (Nat.min nn (length d')) with nn by lia.
    rewrite firstn_app, (firstn_all2 J) by lia. rewrite HJ.
    replace (Z.to_nat (msz - 1) - nn - (Z.to_nat (msz - 1) - nn))%nat with 0%nat by lia.
    cbn [firstn]. rewrite app_nil_r, <- app_assoc. reflexivity. }
  split; [|exact HV].
  rewrite HV. replace (Z.to_nat msz) with (S (Z.to_nat (msz - 1))) by lia.
  rewrite upd_firstn_cell.
  2:{ unfold gz_bytes. rewrite length_map, length_firstn. lia. }
  2:{ unfold gz_bytes. rewrite length_map, length_firstn. lia. }
  assert (LC : length (gz_bytes (firstn nn d')) = nn) by (unfold gz_bytes; rewrite length_map, length_firstn; lia).
  rewrite LC, !gz_bytes_app. subst J. rewrite gz_bytes_unsigned. reflexivity.
Qed.

(** Case 2's cell: [n] bytes rounded up to 16 by [& 2032], for [n] up to 256. *)
Lemma al_facts : forall n, 1 <= n <= 256 ->
  n <= Z.land (n + 15) 2032 <= 272 /\ Z.land (n + 15) 2032 mod 16 = 0.
Proof.
  intros n Hn.
  assert (Hall : forallb (fun k => (k <=? Z.land (k + 15) 2032) && (Z.land (k + 15) 2032 <=? 272)
                                   && (Z.land (k + 15) 2032 mod 16 =? 0))
                   (map Z.of_nat (seq 1 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In n (map Z.of_nat (seq 1 256))).
  { apply in_map_iff. exists (Z.to_nat n). split; [lia|]. apply in_seq. lia. }
  specialize (Hall n Hk). repeat (apply andb_prop in Hall as [Hall ?]).
  rewrite Z.leb_le in *. rewrite Z.eqb_eq in *. lia.
Qed.

(** A C result as the harness tests its sign ([bltz a0] / [bgez a0]). *)
Lemma gzw_signed : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> bv_signed (gzw v) = v.
Proof.
  intros v Hv. rewrite zb_signed. unfold gzw.
  assert (M : 0 <= v mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  rewrite unsigned_lit by lia.
  destruct (Z_lt_le_dec v 0) as [Hn|Hp].
  - replace (v mod 2 ^ 64) with (v + 2 ^ 64) by (apply Z.mod_unique with (-1); lia).
    replace (v + 2 ^ 64 <? 2 ^ 63) with false by (symmetry; apply Z.ltb_ge; lia). lia.
  - rewrite Z.mod_small by lia. replace (v <? 2 ^ 63) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma gzw_sign : forall v, - 2 ^ 63 <= v < 2 ^ 63 ->
  (bv_unsigned (gzw v) < 2 ^ 63 -> 0 <= v) /\ (2 ^ 63 <= bv_unsigned (gzw v) -> v < 0).
Proof.
  intros v Hv. pose proof (gzw_signed v Hv) as S. rewrite zb_signed in S.
  pose proof (bv_unsigned_in_range 64 (gzw v)) as R. unfold bv_modulus in R.
  split; intros H.
  - rewrite (proj2 (Z.ltb_lt _ _) H) in S. lia.
  - rewrite (proj2 (Z.ltb_ge _ _) H) in S. lia.
Qed.

(** A C result tested against 0 ([beqz a0]). *)
Lemma gzw_zero : forall v, - 2 ^ 63 <= v < 2 ^ 63 -> (bv_unsigned (gzw v) = 0 <-> v = 0).
Proof.
  intros v Hv. pose proof (gzw_signed v Hv) as S. rewrite zb_signed in S.
  split; intros H.
  - rewrite H in S. destruct (0 <? 2 ^ 63) eqn:E; [lia | vm_compute in E; discriminate E].
  - subst v. reflexivity.
Qed.

(** The size operand of cases 1, 2 and 11/3-4 ([(b & 15) + 1]) and its cell's 16 bytes. *)
Lemma sz_facts : forall b, 0 <= b < 256 ->
  1 <= Z.land b 15 + 1 <= 16 /\ Z.land (Z.land b 15 + 1 + 15) 48 = 16.
Proof.
  intros b Hb.
  assert (Hall : forallb (fun k => (1 <=? Z.land k 15 + 1) && (Z.land k 15 + 1 <=? 16)
                                   && (Z.land (Z.land k 15 + 1 + 15) 48 =? 16))
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In b (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia. }
  specialize (Hall b Hk). repeat (apply andb_prop in Hall as [Hall ?]).
  rewrite Z.leb_le in *. rewrite Z.eqb_eq in *. lia.
Qed.

(** A case's cell (HarnessPro's [mode_vla_bytes], from one byte up): the copy of [nn] input bytes, the stack bytes
    [jr] after it, and the NUL at [sz - 1]; its first [sz] bytes are the model's [vla_bytes] for the uninitialized
    bytes [J]. *)
Lemma cell_vla_bytes : forall (d' : list Z) (msz : Z) (nn : nat) (jr : list byte),
  1 <= msz <= 16 -> Z.of_nat nn = (if zlen d' <? msz then zlen d' else msz - 1) -> length jr = (16 - nn)%nat ->
  let J := map bv_unsigned (firstn (Z.to_nat (msz - 1) - nn) jr) in
  firstn (Z.to_nat msz) (upd (gz_bytes (firstn nn d') ++ jr) (Z.to_nat (msz - 1)) (Z_to_bv 8 0))
    = gz_bytes (vla_bytes (vla_peek msz d') J)
  /\ vla_bytes (vla_peek msz d') J = firstn nn d' ++ J ++ [0].
Proof.
  intros d' msz nn jr Hm Hnn Hjr J.
  assert (Hle : (nn <= length d')%nat /\ (nn <= Z.to_nat (msz - 1))%nat).
  { unfold zlen in Hnn. destruct (Z.ltb_spec (Z.of_nat (length d')) msz); lia. }
  assert (HJ : length J = (Z.to_nat (msz - 1) - nn)%nat).
  { subst J. rewrite length_map, length_firstn. lia. }
  assert (HV : vla_bytes (vla_peek msz d') J = firstn nn d' ++ J ++ [0]).
  { unfold vla_bytes, vla_peek. cbn [v_size v_copy].
    replace (Z.to_nat (if msz <=? zlen d' then msz - 1 else zlen d')) with nn
      by (unfold zlen in *; destruct (Z.leb_spec msz (Z.of_nat (length d'))), (Z.ltb_spec (Z.of_nat (length d')) msz);
          lia).
    replace (1 <=? msz) with true by (symmetry; apply Z.leb_le; lia).
    rewrite firstn_app, firstn_all2 by (rewrite length_firstn; lia). rewrite length_firstn.
    replace (Nat.min nn (length d')) with nn by lia.
    rewrite firstn_app, (firstn_all2 J) by lia. rewrite HJ.
    replace (Z.to_nat (msz - 1) - nn - (Z.to_nat (msz - 1) - nn))%nat with 0%nat by lia.
    cbn [firstn]. rewrite app_nil_r, <- app_assoc. reflexivity. }
  split; [|exact HV].
  rewrite HV. replace (Z.to_nat msz) with (S (Z.to_nat (msz - 1))) by lia.
  rewrite upd_firstn_cell.
  2:{ unfold gz_bytes. rewrite length_map, length_firstn. lia. }
  2:{ unfold gz_bytes. rewrite length_map, length_firstn. lia. }
  assert (LC : length (gz_bytes (firstn nn d')) = nn) by (unfold gz_bytes; rewrite length_map, length_firstn; lia).
  rewrite LC, !gz_bytes_app. subst J. rewrite gz_bytes_unsigned. reflexivity.
Qed.

Set Default Proof Using "All".

Section Kit.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
(** HarnessPro's L_fclient and L_csub. *)
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** A stack cell's bytes come in through [h_vla_open] (HarnessPro's VLA_OPEN and VLA_CLOSE). *)
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at psegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM psegs (k bs) s Q ms ->
  implM psegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

Lemma igb : forall A B (m : M St A) (f : A -> M St B) s Q1 Q ms,
  implM psegs m s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> implM psegs (f a) s' Q ms') ->
  implM psegs (gbind gops m f) s Q ms.
Proof. intros. rewrite GBIND. eapply implM_bind; eauto. Qed.

(** A call whose model is [ret a]: the machine's return is the rest's start, in the same state. *)
Lemma pure_call : forall A B (a : A) (P : M St B) s Q1 Q ms,
  implM psegs (gret gops a) s Q1 ms -> (forall ms', Q1 a s ms' -> implM psegs P s Q ms') -> implM psegs P s Q ms.
Proof. intros A B a P s Q1 Q ms H K. rewrite GRET in H. eapply implM_evt; [exact H | exact K]. Qed.

Lemma gz_room_mono : forall (f : option G) a b, b <= a -> gz_room f a -> gz_room f b.
Proof. intros f a b Hab H g Hg. specialize (H g Hg). lia. Qed.

Lemma room_k : forall (f : option G) (k : nat), croom k f -> hroom k f.
Proof.
  intros f k [H [L _]]. split; [eapply gz_room_mono; [| exact H] | eapply gz_low_mono; [| exact L]].
  - assert (0 <= 2 ^ 32) by (apply Z.pow_nonneg; lia). lia.
  - lia.
Qed.

Lemma room_0 : forall (f : option G) (k : nat), croom k f -> gz_room f 0.
Proof.
  intros f k [H _]. eapply gz_room_mono; [| exact H].
  assert (0 <= 2 ^ 32) by (apply Z.pow_nonneg; lia). assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia). nia.
Qed.

Lemma frame_carry0 : forall c s s' m m' sp A cs,
  frame c s s' m m' sp [] -> rw_cells psegs m A cs -> bv_unsigned sp <= A -> rw_cells psegs m' A cs.
Proof.
  intros c s s' m m' sp A cs FRM H HA.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (rw_cells_agree psegs m m' A cs H). intros x Hx. eapply L_above; [exact FRM | lia | exact I].
Qed.

(** The harness's world across a call that owns [owned r] before and [owned r'] after, writes no client memory,
    and leaves the handle [r'] at [file']: the input still to decode loses its decoded prefix [pre]. *)
Lemma hw_call : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp pre rest s' m' (r' : option G) file',
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) ->
  frame c s s' m m' (wz (bv_unsigned sp0 + -160)) [] ->
  env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo ->
  gzf s' m' file' r' -> mode_ok r' -> api_ok r' ->
  hworld c s0st m00 lo sp0 tp rsav s' m' r' file' (dp + zlen pre) rest.
Proof.
  intros until file'. intros HW FRM ENV' GZF' MOK' API'.
  destruct HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                  & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGztell) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -160)) = bv_unsigned sp0 + -160) by (apply unsigned_lit; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  destruct (L_fclient _ _ _ _ _ _ _ _ _ FRM CLI ltac:(intros ? ?; exact I)) as [AG CLI'].
  pose proof (bytes_at_agree psegs _ _ _ _ DATA ltac:(unfold gz_bytes; rewrite length_map; exact AG)) as DATA'.
  rewrite gz_bytes_app in DATA'. apply bytes_at_app in DATA' as [_ DATA'].
  unfold gz_bytes at 1 in DATA'. rewrite length_map in DATA'.
  destruct CELLS as ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in FR0; [| rewrite SPU; lia].
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in RTPL; [| rewrite SPU; lia].
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in FRJ; [| rewrite SPU; lia].
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in FR3; [| rewrite SPU; lia].
  apply (frame_carry0 _ _ _ _ _ _ _ _ FRM) in CELL; [| rewrite SPU; lia].
  apply Forall_app in DRNG as [_ DRNG].
  unfold HarnessDefs.hworld, hcells.
  split; [exact ENV0|]. split.
  { eapply L_ftr; [exact FACC|]. eapply L_fmono; [exact FRM | rewrite SPU; lia | intros ? Hxx; exact Hxx]. }
  split; [exact ENV'|]. split; [exact GZF'|]. split; [exact MOK'|]. split; [exact API'|].
  split; [split; [exists z0, j1; exact FR0 | split; [exact RTPL | split; [exists j2; exact FRJ | split;
           [exact FR3 | split; [exists cb; exact CELL | exact LRS]]]]]|].
  split; [unfold zlen; exact DATA'|].
  split; [exact DRNG|].
  split; [eapply L_csub; [exact CLI' | lia | lia | lia]|].
  repeat split; try lia; assumption.
Qed.

(** The join after a call that ends no call: the handle [r'] at [file'], the decoded bytes [pre] consumed. *)
Lemma join_gen : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp pre rest s' m'
    (r' : option G) file' (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) ->
  frame c s s' m m' (wz (bv_unsigned sp0 + -160)) [] ->
  env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo ->
  gzf s' m' file' r' -> mode_ok r' -> api_ok r' -> frm0 fc -> hroom k r' ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest (r', false) s'
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file') a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 0x10788) t3 t4 t5 t6)
        F (wz loop_join) fc None m' (seg_rom psegs)).
Proof.
  intros until fc. intros HW FRM ENV' GZF' MOK' API' FC ROOM.
  unfold HarnessDefs.at_join.
  exists file', ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, (wz (dp + zlen pre)), s3v, s4v, (wz 26),
    (wz (zlen rest)), (wz (Z.of_nat k)), (wz 79), (wz 0x10788), s11v, t3, t4, t5, t6, F, fc, m'.
  cbn [fst snd].
  split; [exact (hw_call _ _ _ _ _ _ _ _ _ _ _ _ pre rest _ _ _ _ HW FRM ENV' GZF' MOK' API')|].
  split; [exact FC|]. split; [exact ROOM|]. reflexivity.
Qed.

(** The exit after a call whose result ends the call ([goto exit], -1 in s4). *)
Lemma join_stop : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp pre rest s' m'
    (r' : option G) file' (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) ->
  frame c s s' m m' (wz (bv_unsigned sp0 + -160)) [] ->
  env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo ->
  gzf s' m' file' r' -> mode_ok r' -> api_ok r' -> frm0 fc -> hroom k r' ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest (r', true) s'
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file') a0 a1 a2 a3 a4 a5 a6 a7
             s2v s3v (wz (-1)) s5v s11v s6v s7v s9v (wz (bv_unsigned sp0 + -144)) s10v t3 t4 t5 t6)
        F (wz loop_exit) fc None m' (seg_rom psegs)).
Proof.
  intros until fc. intros HW FRM ENV' GZF' MOK' API' FC ROOM.
  unfold HarnessDefs.at_join.
  exists file', ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2v, s3v, (wz (-1)), s5v, s6v, s7v, s9v, s10v, s11v,
    t3, t4, t5, t6, F, fc, m'.
  cbn [fst snd].
  split; [exact (hw_call _ _ _ _ _ _ _ _ _ _ _ _ pre rest _ _ _ _ HW FRM ENV' GZF' MOK' API')|].
  split; [exact FC|]. split; [exact ROOM|]. reflexivity.
Qed.

(** The join after a call that ends no call: the handle [r'] still at [file], one byte decoded. *)
Lemma join_after : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp b d' s' m'
    (r' : option G) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: d') ->
  frame c s s' m m' (wz (bv_unsigned sp0 + -160)) [] ->
  env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo ->
  gzf s' m' file r' -> mode_ok r' -> api_ok r' -> frm0 fc -> hroom k r' ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + 1) d' (r', false) s'
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 1)) s3v s4v (wz 26) s11v (wz (zlen d')) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 0x10788) t3 t4 t5 t6)
        F (wz loop_join) fc None m' (seg_rom psegs)).
Proof.
  intros until fc. intros HW FRM ENV' GZF' MOK' API' FC ROOM.
  exact (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp [b] d' s' m' r' file ra t0 t1 t2 a0 a1 a2 a3 a4 a5
           a6 a7 s3v s4v s11v t3 t4 t5 t6 F fc HW FRM ENV' GZF' MOK' API' FC ROOM).
Qed.

(** After an API call ([GzContracts.res_file] and [gz_step]): the handle is still at [file], NULL stays NULL (a
    live handle at [file] is not at 0), its mode stays, and its room shrinks by at most the call's [kk]. *)
Lemma gzf_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f : option G) (r : option G * Z) a0' kk,
  gzf s m file f -> res_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file r s' m' a0' ->
  gz_step f (fst r) kk -> gzf s' m' file (fst r).
Proof.
  intros s m s' m' file f r a0' kk GZ [_ RF] [LIVE _]. revert RF LIVE. destruct (fst r) as [g'|]; intros RF LIVE.
  - exact RF.
  - rewrite (LIVE eq_refl) in GZ. destruct GZ as [R0 _].
    split; [exact R0 | intros g HH; discriminate HH].
Qed.

Lemma live_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) g',
  gzf s m file f -> gzf s' m' file f' -> f' = Some g' -> exists g, f = Some g.
Proof.
  intros s m s' m' file f f' g' GZ GZ' E. destruct f as [g|]; [exists g; reflexivity|].
  exfalso. destruct GZ as [R0 _]. destruct GZ' as [_ B]. destruct (B g' E) as (_ & FP & _).
  unfold gzf_rel in R0. cbn in R0. lia.
Qed.

Lemma hw_mode : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> mode_ok r.
Proof. intros until rest. intros (_ & _ & _ & _ & MOK & _). exact MOK. Qed.

Lemma hw_api : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> api_ok r.
Proof. intros until rest. intros (_ & _ & _ & _ & _ & API & _). exact API. Qed.

Lemma mode_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk,
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> mode_ok f -> mode_ok f'.
Proof.
  intros s m s' m' file f f' kk GZ GZ' [_ STEP] MOK g' Hg'.
  destruct (live_after _ _ _ _ _ _ _ _ GZ GZ' Hg') as [g Hg].
  destruct (STEP g g' Hg Hg') as [EM _]. rewrite EM. exact (MOK g Hg).
Qed.

(** The room above, across a call: [gz_used] grows by at most the call's [kk] (from 0 when it was below: gzungetc
    leaves it negative), so the room left needs [a + kk] at most POS_MAX as well. *)
Lemma room_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk a,
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> gz_room f (a + kk) -> a + kk <= POS_MAX ->
  gz_room f' a.
Proof.
  intros s m s' m' file f f' kk a GZ GZ' [_ STEP] ROOM HA g' Hg'.
  destruct (live_after _ _ _ _ _ _ _ _ GZ GZ' Hg') as [g Hg].
  destruct (STEP g g' Hg Hg') as [_ EU]. specialize (ROOM g Hg). unfold gz_used in EU. lia.
Qed.

(** The lower room: [x.pos] drops by at most one below min(0, old) ([gz_step]'s last clause). *)
Lemma low_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk a,
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> gz_low f (a + 1) -> gz_low f' a.
Proof.
  intros s m s' m' file f f' kk a GZ GZ' [_ STEP] LOW g' Hg'.
  destruct (live_after _ _ _ _ _ _ _ _ GZ GZ' Hg') as [g Hg].
  destruct (STEP g g' Hg Hg') as (_ & _ & _ & EL). specialize (LOW g Hg). lia.
Qed.

Lemma hroom_after : forall (s : St) (m : mem) (s' : St) (m' : mem) file (f f' : option G) kk (k : nat),
  gzf s m file f -> gzf s' m' file f' -> gz_step f f' kk -> 0 <= kk <= 2 ^ 32 ->
  croom k f -> hroom k f'.
Proof.
  intros s m s' m' file f f' kk k GZ GZ' STEP HK [ROOM [LOW KB]]. unfold hroom.
  split; [| exact (low_after _ _ _ _ _ _ _ _ _ GZ GZ' STEP LOW)].
  eapply room_after; [exact GZ | exact GZ' | exact STEP | |].
  - eapply gz_room_mono; [| exact ROOM]. lia.
  - assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
    assert (E62 : POS_MAX = 4611686018427387904) by reflexivity. rewrite ?E61, ?E32, ?E62 in *. lia.
Qed.

(** A handle survives writes that keep its allocations ([keeps (gz_fp g)]): everything [gz_rel] reads is in
    them, but for a caller buffer still pending, which [api_ok]'s [src_ok] rules out.  The stream relations
    come along by the instance's keep laws. *)
Lemma keeps_head : forall m m' (g : G) A n,
  keeps psegs (gz_fp addr dblocks iblocks g) m m' -> addr (g_self g) <= A -> A + n <= addr (g_self g) + GZ_STATE_SIZE ->
  agree_on m m' A n.
Proof.
  intros m m' g A n K H1 H2. eapply keeps_agree_iv; [exact K | | exact H1 | exact H2].
  unfold gz_fp, gz_allocs, fp_of. cbn [map fst snd]. left. reflexivity.
Qed.

Lemma keeps_owned : forall m m' (g : G) pn A n,
  keeps psegs (gz_fp addr dblocks iblocks g) m m' -> In pn (gz_owned dblocks iblocks g) ->
  addr (fst pn) <= A -> A + n <= addr (fst pn) + snd pn -> agree_on m m' A n.
Proof.
  intros m m' g pn A n K Hin H1 H2. eapply keeps_agree_iv; [exact K | | exact H1 | exact H2].
  unfold gz_fp, gz_allocs, fp_of. cbn [map]. right.
  exact (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Hin).
Qed.

Lemma owned_path : forall (g : G), In (fst (g_path g), zlen (snd (g_path g)) + 1) (gz_owned dblocks iblocks g).
Proof. intros g. unfold gz_owned. apply in_or_app. right. left. reflexivity. Qed.

Lemma owned_msg : forall (g : G) p bs, g_msg g = Some (p, bs) -> In (p, zlen bs + 1) (gz_owned dblocks iblocks g).
Proof. intros g p bs E. unfold gz_owned. apply in_or_app. right. right. apply in_or_app. left. rewrite E. left. reflexivity. Qed.

Lemma owned_in : forall (g : G) p, g_size g <> 0 -> b_ptr (g_in g) = Some p ->
  In (p, zlen (b_data (g_in g))) (gz_owned dblocks iblocks g).
Proof.
  intros g p Hs E. unfold gz_owned. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  apply in_or_app. left. apply in_or_app. left. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma owned_out : forall (g : G) p, g_size g <> 0 -> b_ptr (g_out g) = Some p ->
  In (p, zlen (b_data (g_out g))) (gz_owned dblocks iblocks g).
Proof.
  intros g p Hs E. unfold gz_owned. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  apply in_or_app. left. apply in_or_app. right. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma owned_z : forall (g : G) pn, In pn (z_allocs dblocks iblocks g) -> In pn (gz_owned dblocks iblocks g).
Proof. intros g pn H. unfold gz_owned. apply in_or_app. right. right. apply in_or_app. right. exact H. Qed.

Lemma zlen_gz_bytes : forall l, Z.of_nat (length (gz_bytes l)) = zlen l.
Proof. intros l. unfold gz_bytes, zlen. rewrite length_map. reflexivity. Qed.

Lemma zlen_snoc0 : forall (l : list Z), zlen (l ++ [0]) = zlen l + 1.
Proof. intros l. unfold zlen. rewrite length_app. cbn [length]. lia. Qed.

Lemma gz_rel_keep : forall m m' (g : G),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m (addr (g_self g)) g ->
  src_ok g -> keeps psegs (gz_fp addr dblocks iblocks g) m m' ->
  gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g.
Proof.
  intros m m' g ZRDK ZRIK REL SRC K.
  destruct REL as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                   & p1 & p2 & HEAD & ZS & FIELDS & MEM & ZST & DISJ & RNG).
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  destruct FIELDS as (FIN & FOUT & FNXT & FRD & FWR & FSK & FNI & FCL).
  destruct MEM as (MIN & MOUT & MSRC & MPATH & MMSG).
  split; [|split; [|split; [|split; [|split]]]].
  - eapply rw_cells_agree; [exact HEAD|]. rewrite gz_head_size.
    apply keeps_head with (g := g); [exact K | lia | unfold GZ_STATE_SIZE; lia].
  - eapply rw_cells_agree; [exact ZS|]. rewrite zs_head_size.
    apply keeps_head with (g := g); [exact K | unfold GZ_OFF_STRM; lia | unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia].
  - exact (conj FIN (conj FOUT (conj FNXT (conj FRD (conj FWR (conj FSK (conj FNI FCL))))))).
  - split; [|split; [|split; [|split]]].
    + intros Hs. destruct (FIN Hs) as (p & Ep & ->). eapply u8arr_agree; [exact (MIN Hs)|].
      rewrite zlen_gz_bytes. apply (keeps_owned m m' g _ _ _ K (owned_in g p Hs Ep)); cbn [fst snd]; lia.
    + intros Hl. destruct (FOUT Hl) as (p & Ep & ->). eapply u8arr_agree; [exact (MOUT Hl)|].
      rewrite zlen_gz_bytes. apply (keeps_owned m m' g _ _ _ K (owned_out g p (proj1 Hl) Ep)); cbn [fst snd]; lia.
    + intros Ha. destruct (SRC Ha) as [off Eoff]. specialize (MSRC Ha). rewrite Eoff in MSRC |- *. exact MSRC.
    + eapply u8arr_agree; [exact MPATH|]. rewrite zlen_gz_bytes, zlen_snoc0.
      apply (keeps_owned m m' g _ _ _ K (owned_path g)); cbn [fst snd]; lia.
    + intros p bs Em. eapply u8arr_agree; [exact (MMSG p bs Em)|]. rewrite zlen_gz_bytes, zlen_snoc0.
      apply (keeps_owned m m' g _ _ _ K (owned_msg g p bs Em)); cbn [fst snd]; lia.
  - unfold gz_zstate in *. revert ZST. destruct (s_z (g_strm g)) as [|d|i] eqn:EZ; intros ZST.
    + destruct ZST as [j Zj]. exists j. eapply rw_cells_agree; [exact Zj|].
      apply keeps_head with (g := g); [exact K | unfold GZ_OFF_STRM, ZSTREAM_PUB; lia |].
      cbn [cells_size csize Nat.add]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + destruct ZST as (Z1 & Z2 & Z3). split; [|split; assumption].
      apply (ZRDK _ m m' _ d Z1). eapply keeps_sub; [exact K|].
      apply not_outside_sub. apply Forall_cons.
      * exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split.
        { unfold gz_fp, gz_allocs, fp_of. cbn [map fst snd]. left. reflexivity. }
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      * apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        unfold gz_fp, gz_allocs, fp_of. cbn [map]. right.
        apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))).
        apply owned_z. unfold z_allocs. rewrite EZ. exact Hpn.
    + destruct ZST as (Z1 & Z2 & Z3). split; [|split; assumption].
      apply (ZRIK m m' _ i Z1). eapply keeps_sub; [exact K|].
      apply not_outside_sub. apply Forall_cons.
      * exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split.
        { unfold gz_fp, gz_allocs, fp_of. cbn [map fst snd]. left. reflexivity. }
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      * apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        unfold gz_fp, gz_allocs, fp_of. cbn [map]. right.
        apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))).
        apply owned_z. unfold z_allocs. rewrite EZ. exact Hpn.
  - split; assumption.
Qed.

Lemma gzf_keep : forall (s : St) (m m' : mem) file (f : option G),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzf s m file f -> api_ok f -> keeps psegs (fp_of addr (owned f)) m m' -> gzf s m' file f.
Proof.
  intros s m m' file f ZRDK ZRIK [REL OK] API K. split; [|exact OK].
  destruct f as [g|]; [|exact REL].
  destruct REL as [-> REL]. split; [reflexivity|].
  apply (gz_rel_keep m m' g ZRDK ZRIK REL); [exact (proj1 (API g eq_refl)) | exact K].
Qed.

(** The harness's own writes on the free stack (a case's cell) leave the handle alone. *)
Lemma gzf_local : forall c (s : St) (m m1 : mem) file (r : option G) (sp0 tp : word) lo,
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  env c s m (owned r) (wz (bv_unsigned sp0 + -160)) tp lo -> gzf s m file r -> api_ok r ->
  munch [(lo, bv_unsigned sp0 + -160)] m m1 -> wmono psegs m m1 -> 0 <= bv_unsigned sp0 + -160 ->
  gzf s m1 file r.
Proof.
  intros c s m m1 file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM SP.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  eapply gzf_keep; [exact ZRDK | exact ZRIK | exact GZF | exact API |].
  apply (munch_keeps psegs _ _ _ _ MU WM).
  pose proof LAWS as (_ & _ & L_sep & _).
  pose proof (L_sep _ _ _ _ _ _ _ ENV) as SEP. rewrite unsigned_lit in SEP by lia.
  exact (outside_one_of _ _ _ SEP).
Qed.

Lemma cells_size_map_C8k : forall l, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity|]. rewrite IH. lia. Qed.

(** Writes into the frame's probe cells [sp0 - 144, sp0 - 120) keep the world (the patched harness's case 2 spills
    s10, the mode cell's stack pointer, to the probe word and reloads it; case 11/1 passes its float through the
    word at sp0 - 136): env and the frame since the harness's entry go up to sp0 (the frame is stack) and back, the
    handle and the input lie outside the frame. *)
Lemma hw_spill : forall c s0st m00 lo sp0 tp rsav s m m1 (r : option G) file dp rest z j1,
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest ->
  munch [(bv_unsigned sp0 + -144, bv_unsigned sp0 + -120)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
  rw_cells psegs m1 (bv_unsigned sp0 + -144) [C8 z; CB 16 j1] ->
  hworld c s0st m00 lo sp0 tp rsav s m1 r file dp rest.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessKit ()) [] "#,^gp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p,2Clp,2Stg0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;S1:Q10Q11Q!sM%;O1S1<O1pB1!t=$=g002]S1>Q19Q!sZ$3;S1?Q19O1!te$Q1=!s%$:g003[p,3ptrp,2DSp,2ISO3O1Q1>!s%$?Q1>O1!sn$?Q1<O1S1@g0053g006VS1A!sc04addrp,3zrdp,7dblocksO6g007mQ!sR-I!sR0ip,7i!sR-9PS1B!tv$!th3!vw&!sa&8GZ_STACK!t@'!sr%5d_tinp,6d_toutp,5i!s7&i!s7&!th'!tF,p,3envp,5framep,6clientfAf@f?f>f=f<f;f:f9f7f6f5f4OOg00:nS1Cg00<ES1Dg00<eS1E!vX%O2S1Fg00=ES1G!s9%g00=eS1Hg00>BS1IQ18f!sN$Jg00>lS1K!y%2?JS1LQ!x}%MO1!s$'S1NO2Q1HQ1JQ!sZ0L!s%'!y^&OO1S1P!s],QO2O4g00?oS1RQ1FO1S1SO3f:f9O3g00@OQ1Af;f:!s4$Af!s4$O2g00C=S1TQ1Af<!tF$!u1$AO2Q!tX%Dg00DVS1Ug00EnS1Vf7O1Q1DQ!s8$GFS1Wg00H^S1XQ!s%Og00I=S1Y!u4%ZO1S1[O1S1\O1S1]!uL'^!uW,_O1S1`!s4'af6O2Q1RQ1UO1O3O3!us$I\S1b!x]%fFfEfD!sH$E!z$%!x#&cO1S1dfBfAfCO7Q1b!y/'!sX$?fDf>fBQ1S!sB&!sr&?f>g00J7S1e!zv5!z15f<!{S$KSS1fQ18!vw,BO2S1g!xI1!xO+2!xL+h!un'!s5%iO2O2S1j!u&+g00L9S1k!}-$!|Z8!}d0!|J]!|/$;f<OB!tD%MSS1l!t<3f<O4!sE%O1S1m!sE=PNS1nf>fBf@O3!s9%QlS1oQ1Af>f:g00SDS1pf9O1!sY'T]S1q!#4_&bg00U>S1rg00UZS1sf0O2S1tg00V8S1uf0g00VTS1v!vt'7!v_%wO1O2O2i201xpB0120S1xf9!tS$!~o,Ff?Q1j!tV$W2S1yQ1>f9O2S1zO5Q1bQ1uQ1sf:O2!s3$rQ1Hf:Q1zO2fC!s:&uQ1zg00XHS1{Q!tT&!xA&|!s6$LQ1PO1S1}O1S1~O2S20!su-Q1HfC!#5R,O2Q!uA,!s%8w!y?/!yG+21O2Q1g!t$$g00XeS22!#4S$Y?S23Q1g!s~$6O1S24O2Q1sO3!tP$gQ1{Q!ty,!s%%!zK&S25O1S26O2S27O2!s$?Q!#81~!#81NG!~e%fC!~N$@!#8;+OOf4!~;&HfGfFQ1d!sM$E!~q1IfHfBfGfAfE!~q2IfBfAQ!~lJ?O6Q!~g2EO2S28Q!~9&29fDfF!t-$Q!~4~!~4+BfAf>f?!~4$Q!~/6?!}5$Q!~&6!s@'nfAfEfC!|P$Q!}x%Af=Q1pf<!}s&Q!}n&xf<!|v2IfBQ29f=Q!|q%<O2S2:!|q/=!|q/=Q2:O2fF!|q+2:Q!|D4F!|D1!{g$28!sK%!{b$Q23Q28Q!{U028Q!{0E!x{,JfIfC!y#$F!x{2JfCfB!x{K@!x{5FO2S2;!x{+<fEfG!x{~!x{2CfBf?f@!x{<@!x{<!s@'nfBfFfD!x{/Bf>Q1pf=!x{4=!x{2JfCQ2<f>!x{&=O2S2=!x{/>!x{/>Q2=O2fG!x{,=!x{5G!x{7;!x{3;!x{2;!x{B!#5'~!#5'OK!zH$H!#53'B!#FH&OOf0!zl+LfKfEfJfDfH!zl2MfFfE!zlKC!zl5IO2S2>!zl+?fHfJ!zl~!zl2FfEfBfC!zl<C!zl<!s@'nfEfIfG!zl/EfAQ1pf@!zl4@!zl2MfFQ2?fA!zl&@O2S2@!zl/A!zl/AQ2@O2fJ!zl,@!zl5J!zl7>!zl3>!zl2>!zlD!x]'N!#:~$!x]ID!x]5JO2S2A!x]+BfIfK!x]~!x]2GfFfCfD!x]<D!x]<!s@'nfFfJfH!x]/FfBQ1pfA!x]4A!x]2NfGQ2BfB!x]&AO2S2C!x]/B!x]/BQ2CO2fK!x],C!x]5K!x]7A!x]3A!x]2A!x]@!#4I~!#4IOOfNfMfL!#4Q'!#B\'!#4I$!zN$PfIfH!zNKF!zN5LO2!zK&fKfM!zH~!zH2JfIfFfG!zH<G!zH<!s@'nfIfMfK!zH/IfEQ1pfD!zH4D!zH2QfJ!v#3MO2S2D!v&'E!zb&DO2S2E!zb/E!zb/EQ2EO2fN!zb,E!zb5N!zb7D!zb3D!zb2D!zbB!wm~!wm-KfJfGfH!wm<H!wm<!s@'nfJfNfL!wm/JfFQ1pfE!wm4E!wm2RfK!wm3NO2S2F!wm'F!wm&EO2S2G!wm/F!wm/FQ2GO2fO!wm,G!wm5O!wm7F!wm3F!wm2F!wm>!#3O~!#3OOSfRfQfP!#3W'!#A$'OOf0!y^~!y^,MfLfIfJ!y^<K!y^<!s@'nfMfQfO!y^/MfIQ1pfH!y^4H!y^2UfN!y^3QO2S2H!y^'I!y^&HO2S2I!y^/I!y^/IQ2IO2fR!y^,I!y^5R!y^7H!y^3H!y^2H!y^@!vR8L!vR<!s@'nfNfRfP!vR/NfJQ1pfI!vR4I!vR2VfO!vR3RO2S2J!vR'J!vR&IO2S2K!vR/J!vR/JQ2KO2fS!vR,K!vR5S!vR7J!vR3J!vR2J!vR<!}0~!}0QWfVfUfT!}8+!#=g'!}0%!xC5N!xC<O!xC+QfUfS!xC/QfMQ1pfL!xC4L!xC2YfR!xC3UO2S2L!xC'M!xC&LO2S2M!xC/M!xC/MQ2MO2fV!xC,M!xC5V!xC7L!xC3L!xC2L!xC>!v68P!v6+RfVfT!v6/RfNQ1pfM!v64M!v62ZfS!v63VO2S2N!v6'N!v6&MO2S2O!v6/N!v6/NQ2OO2fW!v6,O!v65W!v67N!v63N!v62N!v6:!{Q~!{QQ[fZfYfX!{Y+!#9i'!{Q%!x#5R!x#+UfYfW!x#/UfQQ1pfP!x#4P!x#2]fV!x#3YO2S2P!x#'Q!x#&PO2S2Q!x#/Q!x#/QQ2QO2fZ!x#,Q!x#5Z!x#7P!x#3P!x#2P!x#<!ur$VfZfX!ur/VfRQ1pfQ!ur4Q!ur2^fW!ur3ZO2S2R!ur'R!ur&QO2S2S!ur/R!ur/RQ2SO2f[!ur,S!ur5[!ur7R!ur3R!ur2R!ur8!zq~!zqQ_f^f]f\!zy+!#7R'!zq%nfXf\fZ!wc/YfUQ1pfT!wc4T!wc2afZ!wc3]O2S2T!wc'U!wc&TO2S2U!wc/U!wc/UQ2UO2f^!wc,U!wc5^!wc7T!wc3T!wc2T!wc:!ub'ZfVQ1pfU!ub4U!ub2bf[!ub3^O2S2V!ub'V!ub&UO2S2W!ub/V!ub/VQ2WO2f_!ub,W!ub5_!ub7V!ub3V!ub2V!ub6!zE~!zEQcfbfaf`!zM+!#6F'!zE%!wS$\fXQ1pfW!wS4X!wS2ef^!wS3aO2S2X!wS'Y!wS&XO2S2Y!wS/Y!wS/YQ2YO2fb!wS,Y!wS5b!wS7X!wS3X!wS2X!wS8!uJ-Y!uJ2ff_!uJ3bO2S2Z!uJ'Z!uJ&YO2S2[!uJ/Z!uJ/ZQ2[O2fc!uJ,[!uJ5c!uJ7Z!uJ3Z!uJ2Z!uJ4!yu~!yuQgfffefd!y}+!#5J'!yu%!w;'[!w;2ifb!w;3eO2S2\!w;']!w;&\O2S2]!w;/]!w;/]Q2]O2ff!w;,]!w;5f!w;7\!w;3\!w;2\!w;6!u8-jfc!u83fO2S2^!u8'^!u8&]O2S2_!u8/^!u8/^Q2_O2fg!u8,_!u85g!u87^!u83^!u82^!u82!yK~!yKQkfjfifh!yS+!#4P'!#bZ$!sM'lfe!w%3hO!#b0'`!v~&_O2!v{/a!v{/a!sJ&`O2S2`O2fj!w,,`!w,5j!w,6!tF%iO2S2a!w73a!w72a!w74!td'b!td/b!td&aO2S2bO2fk!td,b!td5k!td<jO2S2c!td3c!td2c!td0!xs~!xsQofnfmfl!x{+!#3N'!#3@$!vU$d!vU/e!vU&dO2S2dO2fn!vU,d!vU5n!vU<mO2S2e!vU3e!vU2e!vU2!tU'f!tU&eO2S2fO2fo!tU,f!tU5o!tU<nO2S2g!tU3g!tU2g!tU-!x&~!x&Qsfrfqfp!x2+!~,+!x&%!vF$h!vF&gO2O2fq!vC+!s<%hO2!vJ5r!vJ<qO2S2h!vJ3h!vJ2h!vJ0!t<-i!t<7s!t<<rO2S2i!t<3i!t<2i!t<+!w^~!w^Qwfvfuf!wf,!|p+!|b+!v,$k!v,7v!v,<uO2S2j!v,3j!v,2j!v,-!s}-w!s}<vO2S2k!s}3k!s}2k!s}&!w&~!w&Q{fzfyfx!w2+!{p+!{b,Q1Hfy!un<x!vB'!uk+!s>%yO2S2l!uu2l!uu+!sV4zO2S2m!sV2m!sV$!vK~!vKPp+01@f~f}f|!vV+!z`+!vN$!uJ2|O2!uG1!s=%}O2!uN&bg00Y_S2n!$Rr$Q2nQ1@!s%$TQ1Af|!#>i'p+01!$LJ,Q1UQ1Vf1!$L@&Q1WQ1af!{k$!$Jy&S2oO3S2pO4i212j1pB0121O2i221z!s3$!{C'!t:$z!#?}+~O2S2qQ1Q!t:,WQ1_Q1pg00Z9!$Bo$ZV!sB$>Q1s!tB$>!$L=%1!tR1r!#NB$!uO2{!ym%!uR,@O2S2s!tA&v!$Jy,!$E[$2tO1S2uO1S2v!tc0\!uj3wO4i232j2!uX$3!uX42q!$QU2!t&%x!$DZ&yO1S2zO2g00\7S2{!w`$!w4$|O4!uC=2sQ1iO2Q2oO4i242cb!tO$4O2Q2!sr$SS2|g00]2S2}Q19!y2$1`O3!#;T~!#;TVp+01Dp+01Cp+01B!z7$!{_/!#35'OOfQQ!zx;~!xL0CO2S2~!z{%2pO4!zI'!zD+!sm:!tF$!sp0DO2S30!sp;!xZ,!tN$2~!yg%!zC9!t',HQ30!sP&vO2Q2w!s~&!yT0!sx'2zO2Q!y,-!}P%4!t0@30!y3,!y,-Q2|Q!x{$!~<+!x~~!x~_Hp+01Gp+01Fp+01E!y:7!#5n+OO!$a%$f0!x@9B!x@0F!#5+&!x=/!s\6C!s\0GO2S31!#5e12O1Q2oO3!sn'!x'+!sf+31!y$CD!#4H2HO2S32!y5C!t0/!y87E!y8=!t@$32!y8EE!y8~!y8cLp+01Kp+01Jp+01Ip!yL:!#3[4!yD/!v4-E!wK0IO!#;A24!xZ+!wJ0F!s]0JO2S33!xaCG!xa3KO2S34!s]$S35!xdB!t@$33!xd8H!xd=!tC$34!xdEH!xd4!tK-GQ35!uP>H!uP3LO2S36!{3G!tn'!uM7I!uM=!#6L$6!uMEI!uM0!{1~!{1TPp+01Op+01Np+01Mp!{E:!#5f7!#G\$!v+'I!wC0MO2!zICK!ww3OO2S37!wwGJ!s^0NO2!x%8L!x%=!tJ$37!x%EL!x%2!ss7L!u?3PO2S38!u?G!tV'!u57M!u5=!t@$38!u5EM!u5-!z6~!z6TTp+01Sp+01Rp+01Qp!zJ:!#6d7!#KD$!v34N!wM3RO!#:i;!sd5O!sd3SO2S39!sg8!x10!s_$39!x18Q!x1=P!t;0TO!#;ZEQ!x;~!x;_Xp+01Wp+0!uk%Up!xO:!#3n7!#;Y9Q!wU3U!x;4!wL0R!sS0VO!~p9T!wV=S!sg0WO2S3:!wYET!wY0b!su23:!tT8U!tT=T!tT0X!y+GU!tQ+!y&~!y&T\p+01[p+01Zp+01Yp!y>:!~b8!#9O0U!v20Y!xI:W!vs=W!sg0[!vsGX!vs-!sy7X!sy0\!syGY!sy&!wl~!wlT`p+01_p+01^p+01]p!x$:!~;8!#7,9Z!v90^!v99!s\4[!s\0_!s\5!vm3]!vm~!vm[dp+01cp+01bp+01ap!w%:!{~8!#5_9]!v70a!v7/!v13`!v1&p,4LAWSg00]RQ!$NA2!v3-!u>8O8!#`8$^o!sa83envO5S3;!sL%`O!sL@<!sL%ak!tR@O5S3=!sP%cM!ss:4S3!%#A%dj!uJKO7S3?!s[%fL!s[CO6S3@!sS%gi!uK@A!sL%iE!sL<!tO+6S3!%&q%ji!sQ&!sK$!sE&3S3C!sE%lL!sE9D!sE%n0!sE9E!sE%oS!sE9F!sE$117!vMB!xi'6S3Gg012Z!uPD!sZ,7S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3T!}v~!}vTip+01hp+01gp+01fp+01ep!~75!#657OOf0Q3;Q3TQ1bQ3<Q3S!uR~!uRTmp+01lp+01kp+01jp!uf:!#4r7!uR%!uI%bQ3=Q3R!uR~!uRS21p+020p+01op+01n!uf;!xI8!uR%!uI%bQ3>Q3Q!uR~!uRT5p+024p+023p+022!uf;!xI8!uR%!uI%bQ3?Q3P!uR~!uRT9p+028p+027p+026!uf;!xI8!uR%!uI%bQ3@Q3O!uR~!uRT=p+02<p+02;p+02:!uf;!xI8!uR%!uI%bQ3AQ3N!uR~!uRTAp+02@p+02?p+02>p!uf:!xI8!uR%!uI%bQ3BQ3M!uR~!uRTEp+02Dp+02Cp+02Bp!uf:!xI8!uR%!uI%bQ3CQ3L!uR~!uRTIp+02Hp+02Gp+02Fp!uf:!xI8!uR%!uI%bQ3DQ3K!uR~!uRTMp+02Lp+02Kp+02Jp!uf:!xI8!uR%!uI%bQ3EQ3J!uR~!uRTQp+02Pp+02Op+02Np!uf:!xI8!uR%!uI%bQ3FQ3I!uR~!uRTUp+02Tp+02Sp+02Rp!uf:!xI8!uR%!uI%bQ3GQ3H!uR~!uRTYp+02Xp+02Wp+02Vp!uf:!xI8!uR%GQ3Hg014?!#Ou$!s`%Y!#Ow$!$GH1!t;$!#P-%O2S3UO2f]p+02\!tF,!%'XI!th$O6Q3!s\$!u3$!uB$;O8O5Q1rQ1!sI$YO2p,3STKg015`S3VO!#y}$!sF$,8stack_ofQ3V!$/P$r!s;3!wO-O2O2g017>!u@&!$Sg,s!uV,ZO2S3WO2Q1uQ3Wg0181Q18!%O^$g018!#V{/2[O2S3!$WG$S3Yg01:9S3Z!s},3XO2S3[!ss$X!%M'$g01:`S3\!s|$S3]O2S3^O2S3!$\+%!sT1Q1vQ17O1S3`O2S3a!w?%bg01;>S3cQ3[Q3_!sZ4>f0pB0120Q3`O1S3dO2S3e!u7$;gS3f!s]$[g01<MS3gp-0Q3[O2Q22!s1%Q3[O3eO3g01<gS3hQ1!%S>$u!t$/!s4$Q1>g01=LS3iQ1uf1f0O2O1i251y!sM$5!sS%S3jQ3X!s%$gQ1>!v5$Q3^Q3eg01=jS3k!t1'!s%/{!t=0!s19{!sS&!s~$g01>PS3l!tg+?3S3mQ1{!tg&4O2i261m!sc$6i271n!s1$7!vS$|!tk&1|O2Q3]Q3dg01?WS3ng01@<S3o!tj,3\Q3\!tb:3o!u\'\f0O!$/t&0Q18Q3`!sA'`O2O<OBS3pO<O6f0O4Q3bQ3Z!#Yh1!zM%q!#\v$22!uL%@ZS3rQ3qO1S3sQ1vQ2xO1S3tO3S3uQ3hQ2|Q1>!sp%O1Q3r!s`%O1!t$$|g01A:!s9%Q3rf1!sI$!tx$!t1$2|!vL$3g01AW!vW&3!x;1vQ3qQ3s!uB'sO2Q1`Q3t!s7'tO2S3wO<fiO4Q3ug01B:S3x!uL,!|E$yO1!|4'rQ3yO1!z^$B_S3zQ1|Q26O2S3{!$Nk$!w[$S3|!sW&26!}W%1sQ27O2!%iJ%3}!s/'~!~4'|O2S40g01CGS41g01CcS42!t,%f1!uN$000i282Ha!uT$8S43Q40Q4!tj'27O2S44!t$%pB1!sI$5Q!tr%!}K$46Q!tg+3`!tg+3a!tg+47!s/'8!t&&!tR%3`!tR,!tL'9!tL03aO2S4:!tL1;!tL&1~O2S4<!tL,1~!v5,0!tL,=!s/'>!tL01~!tL5?!ur10O2S4@!tL1Ag01DGS4B!#5\+dO2S4C!$B:%!s`$4CO2S4D!sn'4O2S4E!s4'3!s`,fO2S4!%3`$!t~'!#c&%2Q3gg01E8S4Gg01E^!x>'O2Q3|eS4HO1S4IQ4=f5Q!s3%JQ47f8!s3&KQ3}p-0Q!#3X/Dg01F?S4Lg01FkS4Mg01GWS4N!|g%H@S4O!sO$]O2S4PQ!s?$Q!s:&\O2S4Q!s:1[O2S4R!s:1XQ1YO1O2S4S!s9'YO2O3S4TO3O3!|h$HiS4UO2Q1RQ4L!}0$1?!s0$g01IUS4V!sv$V!te%J3S4WQ1>f2O2S4Xf4g01JQS4Y!$Cm$4f1!sQ%Q!sL%3O2S4Zf4!s5&!wB$[O4S4\O!s`$oS4]!s`$g01KMS4^g01L1S4_!s;'L\S4`g01M;S4aQ4ag01M[S4bg01N;S4cQ!sQ&Q4`Q!sG$Q!sB%_S4d!sB:OCS4e!uD%OnS4f!v4$sO2S4gg01PQS4hg01Q8S4i!sA$!u:$j!t~$Q[S4kO7S4lg01R;S4m!t27f6O6S4nO7g01R_S4oQ4aO1Q4^!sS7Q!u:9Q!u59Q!u0$Q4gQ4hQ!tn&OO2S4pO4Q4kO7!s^Bp!s^-hO2S4q!s^&O7S4rQ!tyC!tbL!xW$s!tb+!s}_jQ!wV$SAS4t!s7$!ww%|O2S4uQ11Q25O1O3!t:&S4v!t=_g01SdS4w!t7$!s+%sQ4qO3!tE&2!|Z$xO3S4y!ue$j!uZ4!x=]w!uf'!uX%iO2S4zO3S4{!xKI{g01TGS4|Q!vH&uQ18!v8+O7O8!s$'g01Tn!sq,bO2S4}g01UPf!#5D'VBS4~g01VbS50!#x/$!s6$WBf0f2O2Q50O3dg01Wn!t}$sf!wL$S51i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!$Q<$<i2=4__x!#@7$=i2>4__x!#>2$>i2?4__x!#uz$?i2@4__p!s^%@!#6^3bQ1tf4!#G~,!s3%rf4f3O2O2S5!#8o%f3!s>%3!$T$%!$X#&5f6O!$Wv$S53f4O2S54!#Hs,Hf5!wj%55!#;0$55Q!#G:$!#92-!s+812<!s+$=!s+$>!s+$?!s+$@!$]T%!#:2&!t-$6!#=V$!#Jl<p+02jQ56f=f?f@p!#vr&`O:i2A7__arith!w3$Ai2B7__sat17!s7$Bi2C!s7&5!s7$Ci2D!s7&3!s7$Di2E!s7&1!s7$Ei2F!s7&2!s7$F!sN'G!s=&4!s7$G!sv'H!s=&6!s7$H!tF'I4cstr!s4$Ii2J4LRS0!s4$Ji2K4SPR!s4%K!z:%1>!#Om/3Y!#<l$YO3g01XMS57!#PB%!$$;/2\O2S5!$8I$S59!$Xa/kO!$Uu-5:fjO5g01YnS5;!sr+59Q1HQ59Q3rg01[CS5<Q5:O1O1O2O4Q!tD+Y!tD0]O2S5=Q1NO2S5>!$Eq'p+01I!$Z70p!$I4&!%~5+S5?p+01DO5Q!tW+YQ5>!tW$>Q3rQ5<Q5?!tR5!#Ou0^O2S5@!$F%$5AQ2rp+01A!s{/ZQ5A!s{$A!s{&2rO1S5BO1S5C!t%1!$$?$!t+-_O2S5D!t+&EQ2vO2S5F!$Yu/z!v~1Gfy!tK/[Q5F!tK$F!uH'G!uH5\!tB0`O2S5HQ2zO2S5I!$/912^O4S5Jfv!t3/\Q5I!t3$I!t3'J!t3'g01\_S5KQ2|!uq$!ss1_O4!#Ki$!sq+^!tY0bO2S5L!tY&M!t1$M!#L$&2!$'K%7f0g01];S5NQ1^!#K7+!vY$OO2S5Pg01]R!s:%1O6!t;,!$%=/2aO2S5Q!t;&R!t;$R!uF$P!vN'K!#Nf/`O2!u10_!st0cO2S5S!st&T!st$T!st$NQ1^!#S:$!u9/Q1`fo!tj/^Q!ug-!s\%Q1`!s]'g01_?S5U!tI/5S!}6&V!s4$!%2t$S5WQ5Sf6Q!sR-5!$4&$!sX%!|J$X!$a%%2uO1O1S5YO2S5ZQ5SQ!#X$-5SO2S5[Q1u!s@$!{`$!%%,%!s<,!#WU$5]Q3cQ5[Q5\!sB-eO2Q3f!s=$[Q!#W'$5!#W'+!s=$O3eO3Q!#V~<3jQ5S!ss$gQ1>!ta$!#VT$Q!#S]%8O4S5^Q5]!#S`5!ye$_Q1`O3S5`!#Rn'Q5_O1S5aQ3tO3S5b!#SV?3vQ5_Q5a!tO'a!#Rh+wO<fqO4S5cQ5bQ!#R[-!x{$dO1S5e!#R^+!s7%fO2S5gQ3{Q3~Q43Q45Q46Q48Q49Q4;Q4<Q4>Q4?Q4AQ!#N>-lO2S5!$t^$S5i!wg'hO2Q!#N37nO2S5!$pp$S5kO2S5l!#;s-S5mQ4IQ4=Q4JQ47Q4KQ3}!wF$!#Ks$!#Kq&!#J~%1O2S5nQ!#Jr%!#AeA!#BM1!z-$oO3S5pg01`ZS5q!sJ'{!#D+&!tt$rO3S5!#FZ+}Q5!#;^$9!s+$:!s+$;!#@[$!wq&1>Q1Hf!$bz$S5t!{K%f!$a0$S5u!s~&vO3!#>Z$f0!v>+3!uH$wO1S5x!t#$A!#<+$!#<I$!#<f$!s+$E!s+$F!s8-G!sJ-H!s\-I!s+$J!s+$K!tl&5XQ5WO3Q5K!tz%Q4C!t{&y!sE$!~Z'af0Q!#8W1eO2S5z!sT&{Q5Y!#3C'2f6!sS&4C!ua&|!ua&}f0O6i2L1!tg%L!~c0Z!~c-QO2S5~!#9U$60!|p$!|Q$!{0%5eQ!z`J5iQ!y`K!yV[QO2S61O3S62Q!yQ+5p!sE&!v6$3S63!yNX!t&$4!v3$t!sq$S65!yD'Q!y0~>Q5~Q5Z!y03!t]$6!y0:5z!sG&7!w}&8!x~+5!sF$y!u8$f0O!#D>$!xk06!sl$60Q1v!&D7$69O2S6:Q5Sf3!xj~!xja2z!xK%;!xg,!s+%62!sH'v!sH%<!s6&69!s6%=!x}W2zO2S6>!w6&64!w-&?!s|$S6@!y0~!y0/TQ6:!y02!th%A!y045z!xr'!#=N%4DQ1uQ4C!#=C$6!%yi%!s<,!#=C$6CQ3cQ4DQ6B!sB-!#=C%4DQ4D!#=C%4D!#=C'!s=$!#=CE4C!ss$g!ws$C!#=C29O4S6DQ6C!#=C+5d!#ip,Q5f!#='$6E!#='Cd!sS$!#='$f!#='0rO4S6FQ6E!#='/dO2S6GO1S6H!#='+!s7%IO2S6J!#='SmO2S6K!#6{$6L!s{&6K!#=':oO2S6M!sU&NO2S6O!#='/6P!|]w6;!#6I&vQ2yO1S6QO2O3!|b$j!|6TQ6>Q6QO2f0!#<E6!yt$RO1S6S!sg$!|1y1HQ6A!tT$Q4C!yQ+!#5}'2zO2!sD%5zO3g01aAS6T!zr%p-0i2M2hi!u2$M!yg'g01b<S6U!sH%!s</cp-0!s%%g01cAS6VO4S6WO4S6X!}C,bO2Q6TQ1=!t4+!t-%!xG'Y!sy$=O1S6ZQ!t5$!sL/!{=+6XO4S6[!s~%O1!sy$?g01c_S6\O1Q1=Q6Y!sz']!s]$?Q6\O1O1S6^!t#$=Q6YQ6ZQ6[O4S6_Q5;g01d^!sO'Q6]!sf'`!sV$!s=+Q6^Q6_O4S6ag01eKQ6`Q!s1$fAS6b!sO0_Q6b!t8'[!s2$!uE16X!s;%p-0Q6Wg01g8!s1$Vg01giO3O4!s$&3Q5;O4Q1Ag01hZS6c!t5+1AO2O!#Oy$Q6cQ1=!w+&O8Q1HQ4F!#5i%d!sC$>Q6dO2Q4F!y0$d!xj$S6eg01iF!zz+!x=$j1!w/&eQ4Ff0O6O;i2N5lemm!#rz$N!#_k$!z,$!$jp&66!#8X%f!#8X%g!#<S-!#<&~!#<&2!#d2U6<Q4hQ!#;W,!sS@=!#eS/!~vG!#P;$6?Q6@!#`s$6@f0!#`<%!#;r|O8!w?~!w?j3!w?$<!w?I<!w?[5Q6?!w?&?!w?~!w?~!w?s5s!w?$3!w?I3!w?Z5vQ65!w?&5!w?~!w?~!w?s4{Q4hQ!#Tq,!wlE!w?WuQ5v!w?%5v!w?~!w?,i2O2K!#l4$O!s+/i2P2K!#kZ$Pi2Q2K!#lG$Qi2R2K!#99$Ri2S2K!uL%SQ!#iv058O4fNp+02ap+02Zp!#ie$!$;aKWO6S6hp!#c]$!$<r&5=!#Ui$6!s'$jp!$<g&^p+02`p!#aq$dp!$H,&Hg01j`S6k!{r$!#yZ$rf0Q5@!%=7'!#aG/=O2S6lQ1uQ5=!#K&%m!#K&$!s<,!#K&%nQ3cQ6lQ6m!sB-!#K&%6lQ6l!#K&%6l!#K&'!s=$!#aGF=!ss$!#Iq$=!#K&22O4Q6n!#aD5\O2S6o!#K4-3rQ6oO1S6p!#K<%q!#K<B6oQ6p!tI&6p!#K<0kO4Q6q!#K9/]O2S6r!$4s-6rO1O2!#K0J!$/^%!se&4F!#Jx:hO2S6s!$025!#Joq{!#}31!}iDrQ5uf0!}Y'!#JI,2kO2O!sb%!#JCr!t1$Q6jO2S6tf1O6Q!{F/!#q]+!{N%!#Y;&0Q!sS%O?!$Gr%!}O2!|y&!|`,O7g01k>S6uQ1DQ1FQ!&wG&!}>$@!%;D$5AO4Q1SO3S6v!sM2!}C%5@!sG+w!t<-1>g01l\S6x!s\6`Q5DO4S6y!s_$!%Mf$bg01n5S6z!}d%!u4$f1O2Q1uf1Q5HO2O2O1Q6xQ1S!s>$!t$4!u,$Q!#bP$6{!s4'QO2S6|!tr+}f2O!vJ$!t6-c!#~$$uf3Q5L!t604O2g01nNS6~!sX+Q5yf!#}p$f5Q66!sV05O2S70Q!#Ux$!#To$6HQ!#TGI6LQ6Pg01niS71Q!#is%Q6z!~J&24Q1sO3O1S7!#{?&6MQ1Hg01oJS73Q24g01ogS74Q!#TS%O2Q6N!$@i$1000g020DS75!sE%Q3gQ4Gg020kO!$<@'4O2eS76O3Q1bQ6OQ1uQ6!&4Z$O2g021QS77g021mS78!#S<+0O2S79!#Un$7:eQ7:f!$<r$0f6f0f1O2i2T1!#Kg$TS7;Q40Q4@!|a$TS7<f7!$:n$7=Q4=f3!s`&;!s`%!s['!$=n$:!s['?f<!s[&@Q47f6!s[&@!s[1A!s[$4!s['BfA!s[&C!$<$6>Q1DQ4LQ4M!$;3&!$;d'!$;Y'!$;N1ZO2S7DQ4S!$;<$O3Q!$;90S7E!#nI+!$;7+!$:j/!yK$Ff5Q!$;3+2Q4[!$;:-Z!sD/O4!#5C+!$8IPlQ!$9O97O6!$6MCg023LS7G!t@P!#73?q!$8#,!&xK%2S7H!#B]G7HQ4|!#B]-O6Q!$;W~1>Q1!wo$I!tmII!s^,2tO2S7J!#DW,!$:U^!$99-qQ7JO3Q4xO3!$9'8!wtn5pQ4hQ!wdP62!wd-!$8q&!#<b@!s+$=!s+$>!s+$?i2U4__x!$NV$U!s+$@S7K!}s7bQ1t!#7A$bQ1rf3f2!#7M$2f!$X$%240S7L!#??%!$7e'6O2Q1rf6f5O2O2S7MQ1rQ53f!%DT&rQ1Hf4Q1NO2!#8G+!s9%QO!%Eg$!s{'!$7BWU!s+$@S7N!$7K03;O2S7O!$7KE3<fLQ7OfFfHfQp+022O!vt%!#@$-Hi2V2z!$7U$V!#?n,G!s8-!#@4$!#@@$V!#;8+1HQ5w!uw%B!uw%B!s:'QO2S7P!#;K$ei2W2H!xJ%Wi2X2H!$6h$X!s+$L!s+$!#AJZ77O4!#>155yQ66!#=s%f5O2ei2Y2_H!y=$Yi2Z2H!'-B$Z!$U;$n200100001012!s/$!$O}%L!#Hn$g024MS7QQ6vQ6wO2ep+02OO6Q1CQ!#@m-O3fTp+02c!#B+'[!sC$!#LlMYO6S7!$1Z$!#Ll,!&c%$S7SO2S7!t1$!#Lg$f1!#D2%7S!{Q'!#AY%0!z|%0!#AY%!#D;$!#Lc0DO2S7UQ1uQ5D!#Lc$7!&<A%!s<,!#Lc$7WQ3cQ7UQ7V!sB-!#Lc%7UQ7U!#Lc%7U!#Lc'!s=$!#LcFD!ss$!#Lc$D!#Lc24O4Q7W!#Lc5!t}$X!#Lc17XO1S7Y!#Lc$7Z!#LcB7XQ7Y!tI&7Y!#Lc0mO4Q7ZQ3xQ5O!#LV-5O!#LVN!#L&%!se&6s!#LV:jO2!#LSG!$U+4!#@#0!#?m&7DQ!$Sx$S7[Q!$St8!#?&&Xf1Q4\!#>{\!#;mD!#8k'S7\Q4n!#;0Er!#;Rlj!$Me%!#;R%!#:G,!$MW^jQ!$MW'7HQ4zO3S7]!#;IH]!tU0!$M<&!#;ER!#;7$!$KK6r!$M1$2S7^f4O2Q5!$K%,2!s8$21O2!#:d+f3!#:S%iO2S7_!zk%7_f!zL4!#:QE!$Jm%6K!#:;BQ6Kp+02nf=fCp+01dO8!uf$!#S9x7T!ug$6Q!#R18D!#R1%E!#Ot&7`!sM&6yg025eS7a!#7e&4addrQ7R!|j%b!#81->Q!#R37aQ5HO4Q!si3!#8`LZO6S7cO3S7d!#Rs'!#Q^/b!#Rn,Q!#Q-+!t@][O6O3S7e!#SV=L!#SV$7f!s4'QO2S7g!v`+h!#SV5d!#SV,S!tvg^O6S7iO3!{<$!#T9/{!#T9,!&/c$1Q70!#;E0zO2S7jQ1uQ5z!#;E%!&/[%!s<,!#;E%lQ3cQ7jQ7k!sB-!#;E&jQ7j!#;E&j!#;E+jQ7j!#;EFz!ss$!#;E$z!#;E2:O4Q7l!#;E+6G!#;8-6I!#;0%m!#`mCG!sS$!#`m$I!#;00sO4Q7m!#`m/eO2S7nO1S7o!#;@+7n!#NG$p!#;CJ!$BF&7q!w9'j!#;F1!#Us'rO2S7s!#3n-S7tQ71!#WX&Q!#X&'79Q1HQ73Q24Q74!sh'O2Q7r!#Wx+Q75!s@%Q!#WZ&7sQ1uQ7r!sT+7Q78Q5w!tN&ueQ7u!#WC$7;Q7<Q!#Vr,7>Q7?Q!#VN,7AQ7BQ7CQ3}Q7KQ!#Hn3<O2S7v!#HnF=fLQ7vfFfHfRp+023!#Hn6!s+$!#HhT6R!#Hh46R!#Kb'O1e!s[$W!s+$!#HY~{Q67!#HY-!#HS$!#HMNQ7QQ7`Q7b!#HH%PO6p!%'Z'O>!#c^+!#HF+ZQ7RQ!#GP-O7fap+02dp!#ct'Q7!sV$!#mT$p+02af2O8Q1q!u6$Fg027;S7wQ1rg027US7x!uI%f0O3S7yp!$/F%1rQ5Qg0282S7z!sH/{O2O2i2[2iv!u>$[Q7dO3g028O!tf+!#eN+Zp!#9B&!%-C+@p+028g02:2Q1AQ6}Q7e!s\1!%1H$g02;PQ7eQ6{Q6|g02=1!u:%Q!u5$Q!t{%c!t{&LQ!ti%!tc&!sL-Q7f!#>>%g!sJ4!ss2d!ss&S!sO0f0O1!#wv_71Q!$9/%!~Q,5j!~Q0!#3]%O2Q5k!~Q1!s@$!~Q+5!#qT$k!~Q1!$9^&7|eQ7|!~QV!#V`6>Q!#`^:!#`'$!#`G3!#`u,6O2S7}f6!#`u,3Q7F!#`^]7\!#`^:8O6S7~!#`aF=QS80!#G?Z!#]k'!#[TD!#_''!&;g%2S81!#^PL!#`HbMO2S82!t{H82!s^$p!#`=t7JQ4p!#Ki?!wP]!#Ki'5oO!$+gH!sX+61!t]%!wV-!#`:Z!s+$Ui2\4__x6!s4$\!#L/9!s%%bQ7^f6O2!#3x$f1!$pY&2f!%r&+rQ1sf!$pO$f7f6!s>%!#LW&6!s@$21O!#L`$!sm%4!$pS%N!sR,f5Q1QO2!se%!#`4]\!#Lm-!#>G':O2S83!#>GF;Q!#91'HO3Q83Q!#9c'HO3fFfGfPp+021O;!w1$!#>_Z!#7h%!t&'>O3Q1HQ79!v30!s6$QO2!tb,>!%vB$!#>ps!t\11O3Q5X!#9N%~!tL,1!tL&i2]3H!#<:%]!#<@&ef0O6O4O8O:!':2~!':2&!#=O'!#=J,OBg02>5Q1AQ7hp!#=p/ZQ1pp+02YO1p!%V>&SQ6k!#]a&>!sC%2S84Q2|g02?YS85!#Ay3XQ5~!#Ay%!t@$!%9k'!u|$7Q6~!vj&1H!tD%3rQ84O1S8!|S$!#=k'!sC$O2O2S87Q41!#L~0LO2S88Q1uQ5L!#L~$89!|z%!s<,!#L~$8:Q3cQ88Q89!sB-!#L~%88Q88!#L~%88!#L~'!s=$!#L~FL!ss$!#L~$L!#L~27O4Q8:!#aE5aO2S8;!#aE18;O1S8<!#M;$8=!#M;B8;Q8<!tI&8<!#M;0pO4Q8=!#M;&!w}$[O2S8>!#aR-8>O1O2!$9zd!$Mn$Q!#5o5!#`}1QQ7[!#yR3!#?o8[f2Q!%5L47Ff3Q7}!#y3^!#<[D!#98'Q!#?bE!#a3cy!tA1!#=<ejQ7HO3S8?Q4hQ!%3+4!#=4V!sr&!t-$81!#=4-S8@!#CD:9O6!#<rb!#<j-i2^4__p!#I0$^!z2=!#<Z&!~X$A!#=,$MQ54!#<0%3f4!#</$!#41'f4!#Yt$Hf6!#9N%f;!#<Lf!s+$^f0Q1rQ7Pp!%-,$Q1uQ5w!#<RF2!sN$r!}w,hO2!#7=$if>fGp!%nA%20O<!vi$!#bj_i2_5cstr!#u@$_!s+$!#;C087e!#S9$85!#9,%ZQ86O3e!to$!$~`$>Q1<Q1fQ1;O1S8B!#8{$4O2g02A8!sE&!s=,6!sq/!u_&<!#9w+O2O1O3eO9!',3$p!#:B5O4!s{$?Q1UO1!&$t'2af1f0O4S8C!xR,2Q3rQ5<f!'{6$2Q!$V|$1NO2S8D!#?0'4F!#B>$2!#9-$Eg02AWQ1A!#b15!#or'gO2S8!sq'GQ1HQ8!sl%S8H!#b>&8Ip!#UE&bf3f2f!x6$!%Zk$!#;T-f3!tu&2O1O1S8JO2Q8G!tm%8H!#D|%!#;O18FO2S8KQ1uQ8F!#;O%!'EW%!s<,!#;O%MQ3cQ8KQ8L!sB-!#;O&KQ8K!#;O&K!#;O+KQ8K!#;OE8F!ss$!#:+$F!#;O2<O4Q8M!#;O5fO2S8N!#;O2NO1S8O!#;O%P!#;OCNQ8O!tI'O!#;O0uO4Q8P!#ad/!ww$Q!#;O/Q!#u{$xQ5<f5O1!#v?/!s8&!#vCL!#`4%!#@6&w!#vC933O2S8!'?3$S8SO2S8T!#3o-Q71Q6R!#VZ18R!#VZ/!se&O2Q8S!#VZ0!s@$!#VZ'8T!x[$S!#VZ0!tX+4!#wu%S8UeQ8U!#b7V!#6~+!%#`2!#w],ZO4S8V!#=PB!#:?98@!#;DF81!#Op'!$5l,S8W!#;F+W!#:+N!uO,!}Z+0f1O2S8X!#3]$!#N]/!&DD$!$R+$!sW,1!#:&$Y!~?%!sW0!&Xq$!$1O$!#9V:!$k_-?O!#4w&JO1O1fKfHO!$Qq$!#My`1Hf!%:D%f@!#5x+!tE+5O2S8Z!#N408Z!u2%A!#L[%`2H!$S3$`!s+$!#N5-!#N/L!#9p6!#9l&8If3Q8JO3eO:i2a2HA!wi$!$B-$Li2b2cs!s2$bi2c1!sC%cQ!#8o,8CQ8E!#8u+bf3f2O4!#=s3b!s+$cQ6~!#f$+hp+02gp+02f!$S~%d!#7x'e!+1w/!sT1a!sY$p!#f0&dQ1SO7S8[!sW$!t'0!sP$_Q7i!$/m%5|O2S8\!t4/S8]Q1b!#PE~!#PE-a!u++]p+02^OBS8^!tN$!'Zo3!sF%4S8_!sF$m!sF<`!sF$!&FB$!&n482aQ8D!&mw5S8aO2S8!sd$!sR+_Q66Q2rO4S8cQ!&GA62`Q68!&S2,S8dO2S8e!sl3A!%@/2bO4S8fO4S8g!t#;!%'R%!&DG0S8hO2S8iQ5`O2S8jO2S8kO2S8lO2S8mO2S8n!tK$!#@a&!w#$\!#@a%[O1O4S8o!sH$!'@A%!s>%3S8p!'>5-p!yM+Q!y:%\!'&q$p!#OO&qO5S8r!so$u!%po%\O2S8s!#>w&H!s\%8qO2p!#vA%8t!sV&8q!%aF$8u!sT+!sW&e!%ps/!'#t$4CO2S8v!vF$!$Na$3Q!%aY'sO3S8wQ1r!s9$7O2S8xO2S8yO2S8zO2S8{O2S8!{S$}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96!u%%OQ6~Q8[Q96fIp!}+5!}1,!#p@+dQ1!zK$K!$>^$!}/,!sI5ef5p+02Tg02C;S97Q1?Q1cO1S98Q98!{$1!#K?%!~0,kp!#3$'f!tz$gf1f0O7Q1rf0p!#IB%2i2d2lo!yO$dO2i2e2tp!s4$eO2i2f1O!s3$fQ7iQ97!t=?jp!#E4'!$#uM`!#tE$f!ti2gO!#p,&d!s-&e!t,$!tR$!tI4i!tD$p!zH$!tIM_!tI%!t#$d!tL0f!tL,!sH$!#7+4!wv%Q7!tH$!#7+1r!s|+eO2f6!$W$^!$_XqjQ!$_XRf0!$_W-!#D_$!$_Ow!$}]':O;!|a$]Q95f4!s1$^Q94f2!s1$_Q93p+02?!s4$`Q9!{?$!sX%nQ91!s/$bQ8m!zk&8!$_\$!s4$!#6:25{Q!%Tc,2[!&y51p!%~a&RO4O!tW%cQ8lf0!#8>$p+01G!xJ03xQ5B!#I+'5CO2Q7oQ!$+%I7qQ7t!$?b<!x`=!#Y@:!#X]83O6S99!y=A62Q4h!$P?-!#F#E!#nS&7wf!uw$64Q6!$:k&!#Dx&@f!'8`+Q8!$&4$!vE%!s6&NO2S9:O2Q8RO!#CL$!y{e!#CR5!x;&eQ8k!y-&8dp+01@f0Q6fQ!%X,,!s<$O!%X0-9;f~g02CUS9<!#F4'Q6fQ3rQ1\O1S9=O2S9>Q5yO2S9?!v&$6Q6fO2S9@!#H^'6g!sG&AQ9@O2g02D@S9BQ9?Q9@Q!s<$!#RG,r!#RG/r!s=&3i!#rE$0!$ir$!%{v,9CQ9>Q6gQ!&$u8HQ!&$uDH!t3'!%|O$!&$p%Q3m!#Ji$!&$k%!sT$!#tJ$7S9DQ6f!v%$!$5H$fO2Q9=Q69Q3n!#S@%!sk&r!vL$!tG82!&%K&!%Y^&!uI'EQ1\!sr$!t'%9!&$]$Q5yQ5y!#ip&!vp$FO<Q3iQ9@O1O!#6z~!#6z4!#cZV!%/K$5!%r8H!}O&<!}OJQ!#P>'6@Q5t!#MJ$64Q6?!}O,Q!%;bxO4!|'35<Q9;!#O;%5yO2!{^$e!#6X'gQ8jf0Q6AQ8ffz!#6U3!%`J3dO4O1S9G!#Xs-9G!t+$!#6r~!#6r@!#6WI;!#6Wb>!#6WA2z!#TO&!vU231O4!wJ&!#6f~!#6f0iQ5`!#6f&hfsf0Q5|!#6c,afs!#6`0HfrQ!#6[-5|Q3rQ1aO1S9IO2S9J!~H&K!#6[%5|O2S9L!#6['5}!sG&MQ!s<$9BQ9KQ9LQ!s7$!#6V=9CQ9JQ5}!#66_9DQ5|!u'$!#4C$|O2Q9IQ24!#5]N9EQ1a!$rv%1!%]&$!#5E,!#5:'L!#5:~!#5:k!%0l$!#5:O!%{T'!#5:L5v!#5:-5u!#5:~!#5:3!zb%5<Q9H!#5:/L!#5:%fq!#F^'!{{%oQ90f!#F+$pQ8~p+01o!s4$rQ8}p+01k!s4$sQ8|!#J^~!#J^4!#x@Vg!$r]/S9N!#cm'9N!#cmB!t^$uQ!+o9$!s0&1!#be0!#NR$jp+025!#4^k!#`l06~Q8tQ8{!w2v>!w87!#hND!#{PE!#}F'S9O!w8,O!#h#X1rQ8X!$q[$rQ8Yf3!#g1>p+033!#[2+iO2S9P!wk+1!#g35!wkkuQ8z!wkC!#oo-!ww-!wk,7!wk$=!{w}jQ!&0n/1Q1}!&4,-9Q!wu,Q!|/If0!'c&%uf1!&Ab,!|/'Q!wE$1m!|,~vQ8y!|,~!|,o!#q;%?!$Cd'!|8-R!wA,R!|8\1HQ8X!$@x$!#nI,Y!$fc'!#pS=6R!$&@13p+01i!|A~wQ8x!x#q!$-r,!#vf8!$NE2X!$5T$!$5`&!xKD!#9{Y!$Ls,S9S!$44`!su$5r!$3~24l!$2f$!$M:W9S!#Z5:4!%1jE!#3zC5qQ4g!uv+T!{O,T!$4lQ!$J@,7^Q4EQ8A!#~R/1bQ8Af3!&6r&f!'ho%!s3%3!s3$!$3yE!$nv&RQ3aO2Q6RQ23!$#R&f4f=p+01e!%]q%!{~t!#B1~!#B1I!&EZ,v!#8SGrf0!&?d&f1!&VF,!#8S'6R!$r5$!#8Sw!#F?+!s$7!&h2~!&h2R!#{m,p!#lN'p!#n['p!#yM/!$aG1[OOei2g2TR!ul$gi2h5DATA!w`%hi2i4GZF!s4%ii2j3SEP!s3$ji2k4ENV!sA%ki2l3MU!$:#$li2m4ENVT!s4$mi2n3ST!wF%ni2o3SPU!s3$oi2p3SP!tH%pi2q4STK!si%qi2r3LO!s3%ri2s4L_cw!y2$si2t6L_cse!#qm$t!$f]10!$f]2i2u7L_abov!$g<$u!sWEv7L_fmon!#s,$v!sWEw5L_ftr!s5$w!sUEx7L_frefl!s7$x!sWEy4L_!sT&y!sTEz5L_po!v=%z!sUE{6L_push!s6${!sV+1!sV;|5L_ow!&ep$|!sUE}6L_per!&fS$}!sVE~5L_!xK'~!sUD305L_stkpB0130!sUE14L_mi!sT$1!sT?2!sT$23LRS!sS$2i334CELL!s4$!$Rr$4!sg21012112!t=,!sF'1!wB;343FR!ss$34!u2E53FRJ!sS$!#ip$3!tNL!sy<64RTP!uJ%6!sTE73FR!s3$37i383j1!s3%8!tVCi392z!sR%9!u&]i3:3SPB!sm$:i3;2A!u/%;!{ID3<2LO!sR$<!w+E=4DLEN!sT$=!sTE>3D!t%&>!sSE?4DPO!yf%?!sTE@3CLI!sS$@!sSEA4DRNG!sT$A!sTEB4DATA!sT$B!sTEC5CELL!u-%C!sUED3AP!u-%D!sSEE3MOK!sS$E!sSEF3GZF!sS$F!sSEG3ENV!sS$G!{@EH4FACC!sT$H!t%EI4ENV!{6%I!sT=i3J4FR0'!sN$Ji3K3MI1!s3$Ki3L2WM!s2$Li3M2MU!s2$Mi3N2HW!s2$Ni3O4ZRI!v;%Oi3P4ZRD!s4%P!tW$!#u[$2i3Q4rest!s@$Qi3R2dp!s2$Ri3S4file!s4$Si3T1r!s1$Ti3U2m!tY%!$T\$6i3V1s!s7$Vi3W4rsav!s4$!tZ$2ei3X3sp!uh%X!s9$di3Y3m!v1%3Yi3Z4s0!tR&Zi3[1c!s1$[o").
Qed.

(** The world at the case's start, for its call: the handle, the stack bound, the alignment. *)
Lemma hw_call_pre : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest (fn : gz_fn),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest ->
  env c s m (owned r) (wz (bv_unsigned sp0 + -160)) tp lo /\ gzf s m file r
  /\ lo <= bv_unsigned (wz (bv_unsigned sp0 + -160)) - stack_of fn
  /\ bv_unsigned (wz (bv_unsigned sp0 + -160)) mod 16 = 0.
Proof.
  intros until fn. intros (ENV0 & FACC & ENV & GZF & _ & _ & _ & _ & _ & _ & _ & _ & _ & LO & AL & SPB).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK fn) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit by lia.
  split; [exact ENV|]. split; [exact GZF|]. split; [lia|]. Z.div_mod_to_equations. lia.
Qed.

(** The world unchanged: a leaf call that touches no memory. *)
Lemma join_same : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp b d'
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: d') -> frm0 fc ->
  croom k r ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen (b :: d') - zlen d') d' (r, false) s
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 1)) s3v s4v (wz 26) s11v (wz (zlen d')) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 0x10788) t3 t4 t5 t6)
        F (wz loop_join) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof HW as (_ & _ & ENV & GZF & MOK & API & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & L_frefl & _).
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | apply L_frefl | exact ENV | exact GZF | exact MOK | exact API | exact FRM
                     | exact (room_k _ _ ROOM)].
Qed.

End Kit.
