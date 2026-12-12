(* SPDX-License-Identifier: MIT *)
(** * GzU.UPLook (UBSan image, zlib 1.4 port) — ported from GzR.PLook — gz_look's contract on the empty-file paths

    [GzReadContracts.gz_look_stmt] on gzio's image, from the segments of [GzR.RLook] and the callees'
    contracts: [GzCallees] (malloc, free, gfresh), [GzReadCallsG.iinit2_specS] (1.4: the stream 8-aligned, from
    [law_owned_align]), [GzReadCallsG.ireset_spec]
    (1.4: a 'G' handle's first look resets the stream), [GzContracts.gz_error_stmt] and gz_avail's own contract
    ([GzReadContracts.gz_avail_stmt], proved in [GzR.PAvail]).  Section hypotheses beyond [env_laws] as in
    [GzR.PAvail], plus [rd_frame]: a call that frames the client leaves the file behind the handle at its end
    (read, malloc and free do not touch it).
    1.4's gz_look tests direct and junk once the buffers exist ([pl_tst], from both the entry with size <> 0 and
    inflateInit2's Z_OK return): auto-detect (junk -1, direct not -1) reads with gz_avail and returns on the empty
    input; a later member (junk 0) waits with gz_avail at the second call site; a 'G' handle (direct -1, junk -1)
    resets the stream and goes to GZIP with junk 0 ([pl_reset_call], the handle [LookKit14.reset_of]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiInit2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzReadCalls GzRFrame RAvail RLook PAvail
  GzReadCallsG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UTrap UReadCalls UGiPcs URLook UPAvailKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UPLook () := KReplay.lz_vm "#$|/I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz6GzDefs4gzst00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tTi6g_sizeK!t:?1!uhm_z!u0l3s_z!u{ntrmK!u]o1!tjnelf!y=29Datatypes4prod!y]4!sF-list!yEopath!stc5GzRel<ivs_disjoint!syi5gz_fp!v',5Lists7ListDef6Forall!}':3and00C56Stdlib6ZArith6BinInt1Z2ltC!w';3fs!sC>snd!s|<3pow!}3@2!sD=8positive!sKI3!sKG1!y_<6option!yal5g_msgK!t=C1K!{`A1!vy=add!tzj4zlen!#7P8or!yJ@eK!}OA2!tpj=GZ_STATE_SIZE!|[jfp_of!u7B1C!v576eq_ind!tVi:msg_allocsC:!sw^3GzU6UPLook4Look;pl_fp_nobuf!u<88!u<%_r!xi84True!#3R95False00K!s_=!vW99!s_$!vZ$!sE77f_equal!s~82eq!|=4!#51,!sA-!#5m82!{-<>pow_pos_nonneg!sN<:pow!sJ&!#3N;:comparison!|H>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!xw$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#>$<uni!t\?4ki!xt%!t|D6!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI22!t?D3Op2!#;+-!v>8!t[F1!#:3C2!wj<8B!ul&!sH6!zw-CZ!sT$Checker_sou!xG?bool!#3R3!sF31!t@A=!t@0C!{7<4find!#30B!y[G5!wvI5!wVE7!#AW=N02I45stdpp9bitvector;definitions2bv00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#:R_3Lib4Step8rw_cells!suaGzU6UImage5usegsC!ub@;bv_unsigned!vR>Z03I!u[c5Cells4cell00K!sto5!{N<3nat!#Fi-!sE71!tZp1C;!#?Vm5Paths5pl_O2!x7A7Z_to_bv!#F=jg_f!#Bji7gz_hea!#H#j6x_have!#Uijg_x!#Kdjx_pos!#S<lmode!stmwant!#G1o5pl_pa!toj8g_direct!svj7g_level!suj:g_strategy!wXmseek!z9kg_err!}ei8msg_add!suj7pad0_14!sti;GZ_OFF_STRM!tnjzs!#4Lg!tn&ZSTREAM_PUB!#8Wypm!ty`3Lib2FP4frm0!tpv7pl_law!#5]c9GzEnvLaws8env!sye3Lib3Mem7mem_inv!ssd5Frame3stk!#Nf'7Sorting;Permutation!s2/!#^Fa!tD,5munch!sskwmono!#mj9x!u&l3ivl!sqj7outsi!#;ca4Spec5Monad5impl!#3UfOps5gfre!thl1MI!#KM9?!s<2>Riscv!sE+=machine_state!#eWd!uS%8gz_erro!#8ic!#:U%;Z_MEM_ERROR!syjAmsg_out_of_memory!z3d4Exec3ev!#@&c;GzContracts7gz_pos!szp5owne!#:g`3GzR?GzRead!s}+6rd!#FWc3Lib6MState2MS!#3YjmkR!udcU6URLook;PC_GLK_MOUT!sz`6Common8PropExec7seg_rom!#<Zu;pl_er_part!#K=j5g_how!ssj4LOOK!tgks_ain!#B1yhA!#]s59SatDivModCZ_mod!#hs%!#iFB6modulo!#k48or!#k492or!#jj=3sub!uqv6pl_sp'!#_[H!#d3E4!#;=j9implM_!#6qb!~=-6glk_at!#34rF!#34b!sz-7GI_FREE!#5sd!#a3-!v^oh!#Zakg_jun!#R[j7g_againC!#hP:first!sE<5skipn!vGkDglk_fail_to_free_outK!#k,?!#t@/!#nqD5Psatz!#q#7!sO82!tLN1!$4>b!#?u/gz_fn0P!#4hu8pl_hd_of!w}k9!w}$rame!t|}to!t&v9pl_sub_O2!v%cR8GzRFrame<in_gzfp_self!#;`'!|D%4List2In!#@]yown_step!vH~sb!#6`d!vE$B!#qf&_transportI!#n#?!$$I<6to_n!#:=b!tg+=!$;#&_from!tC=of!tC$!~}5;ZifyClasses;rew_iff_rev!#@/<max!snB8or_morph!sNB5mkrel!$0&8!tU%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!so?@!w-%_!xR%_eq!ve<8max_spec!#{rE3!yCeCells:!{%%siz!#n'c!$BA%!#e#%!sy%!x613Nat3ad!$@&+5!uw$8PeanoNa!sF5!v@&4Znat5Nat2Z7inj_add!#4/ypm_!#_C$!#5M5;!$$Y$_impl!$3L<div_mo!$6J83not!|S>u!s}=3di!}5==mod_pos_bou!$&h-!$5]=2!yUd9LiaTuning9zify_don!yXj8gz_!#Wq$!xRu<!#9[$ed_out!#<~~1!$Hk<app!#~cz!$Oic!#CG-=call_c!s5&!#BIc5GzPcU@!sU$callee_pc_u!#EIn9gz!t%&0<!t~`!#QC,:!#QC$mon!#CF{p_mod!}Gd!#_F%6ret_pc!xwo5keeps!utv=pl_after!w|$!t/|!#NG$in!#;#i!$-N%!#;zd!w|-;!w|%_even!#NoM3!#OlJ4!#Z]=3Po!$<NH7!#[JD5!w&c6!#hL$7gz_look!#OGj7GZ_LOOK!$/%o:pl_model!$aMd!#po$7gmalloc!ttp8pl_zcon!#^<k:!#jJ&IN!syfGiPcs9GI_MALLOC!tsk@glk_to_!vo%_!#gbw6pl_A16!~bd!#Nu$<munch_weaken!szj6sub_fp!$Tj9x!$gYa3Lib3Arr5u8a!$3Ekgz_bytes!#>Vy;!uheMem5wr_a!$eV<6length!t9h8!v+$!t<5!$[<%proj1!|CkCglk!#=#%!|F,!#4:n6pl_blk!szp<!sz%!#Nv&!#N56if!$_T,7!#Th%9MorphismsDiff_im!#I1$relation!#Oh6=!#Oh%f!s,$!#Q\=9i!$]O&!#=7J5!sOK7C3!$I>$7tactics<!$`/%_hel!#Jwv7pl_both!w{x!#E0~!{$%fail".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma kit_disj_forall : forall W a n, Forall (fun jv => a + n <= fst jv \/ snd jv <= a) W -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H; cbn; [exact I|].
  apply Forall_cons_iff in H. destruct H as [H1 H2]. cbn [fst snd] in H1. split; [lia| apply IH; exact H2].
Qed.

Section Kit.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation own := (owned dblocks iblocks).

Lemma kit_kx_owned : forall O sp Kx, owned_in addr O Kx -> kx_off addr O sp Kx.
Proof.
  intros O sp Kx H. unfold kx_off, owned_in in *. eapply Forall_impl; [| exact H].
  intros iv Hiv. left. constructor; [exact Hiv| constructor].
Qed.

(** The handle an inflateReset arm returns, from the handle [g] it starts with and the reset stream state [i]. *)
Definition reset_of (g : G) (i : IS) : G :=
  set_direct 0 (set_junk (if g_junk g =? -1 then 0 else 1) (set_how GZIP (set_z (ZInf i) g))).

Ltac kit_rec g :=
  destruct g as [gself [gxh gxn gxp] gmode gfd gpath gsize gwant [gip gid] [gop god] gdirect gjunk ghow gagain gstart
                 geof gpast glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [reset_of set_z set_strm set_direct set_junk set_how g_self g_x g_mode g_fd g_path g_size g_want g_in g_out
       g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
       s_src s_ain s_nout s_aout s_z b_ptr b_data x_have x_next x_pos] in *.

Lemma own_reset : forall (g : G) i i', s_z (g_strm g) = ZInf i -> iblocks i' = iblocks i ->
  own (Some (reset_of g i')) = own (Some g).
Proof.
  intros g i i' Hz Hb. cbn [owned]. unfold gz_allocs, gz_owned, z_allocs. kit_rec g. subst gz.
  rewrite Hb. reflexivity.
Qed.

Lemma ok_reset : forall (g : G) i, gz_ok g -> g_mode g = GZ_READ -> gz_ok (reset_of g i).
Proof.
  intros g i H Hm. unfold gz_ok, out_live, in_int in *. kit_rec g. subst gmode.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj _ (conj _ (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - unfold GZIP. lia.
  - intros [Hs _]. apply H23. split; [exact Hs| left; reflexivity].
Qed.

Lemma fields_reset : forall (g : G) i inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (reset_of g i) inp outp nxt start skip ni no GZIP eof past rst ao.
Proof.
  intros g i inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8) Hm.
  unfold out_live, comp_live in *. kit_rec g. subst gmode.
  refine (conj F1 (conj _ (conj _ (conj _ (conj F5 (conj F6 (conj F7 (conj _ _)))))))).
  - intros [Hs _]. exact (F2 (conj Hs (or_introl eq_refl))).
  - intros [Hs _] Hh. exact (F3 (conj Hs (or_introl eq_refl)) Hh).
  - intros Hm. destruct (F4 Hm) as (E1 & _ & E3 & E4). exact (conj E1 (conj eq_refl (conj E3 E4))).
  - intros (_ & Hw & _). exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
  -
    intros Hw. exfalso. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
Qed.

(** The empty-read invariant after a 'G' handle's first look (junk -1 to 0). *)
Lemma er_reset : forall (g : G) i, gz_er (Some g) -> g_mode g = GZ_READ -> g_size g <> 0 -> g_junk g = -1 ->
  gz_er (Some (reset_of g i)).
Proof.
  intros g i H Hm Hs Hj g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  clear H. kit_rec g. subst gjunk. cbn [Z.eqb Pos.eqb].
  refine (conj (or_intror (conj eq_refl (conj eq_refl Hs))) (conj (or_intror (or_introl eq_refl)) (conj H3 (conj H4
         (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj _ (conj _ (conj H12 (conj H13 (conj (or_intror eq_refl)
         (conj _ _))))))))))))))).
  - intros E. exfalso. exact (Hs E).
  - intros _. exists i. reflexivity.
  - intros E. destruct (H15 E) as [E1 _]. exact (conj E1 eq_refl).
  - (* (R) slot 16: a reset handle has again 0 *)
    first [reflexivity | exact H16].
Qed.

(** What a handle owns besides its block and its stream's blocks. *)
Definition noz (g : G) : list (ptr * Z) :=
  (buf_allocs (g_in g) ++ buf_allocs (g_out g)) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g.

Lemma ivs_disjoint_app_sep : forall L1 L2, ivs_disjoint (L1 ++ L2) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) L2) L1.
Proof.
  induction L1 as [|a L1 IH]; intros L2 H; [constructor|]. cbn [app ivs_disjoint] in H. destruct H as [Ha H].
  constructor; [| apply IH; exact H]. apply Forall_app in Ha. exact (proj2 Ha).
Qed.

(** Each of them misses the state block and every block of the stream. *)
Lemma noz_sep : forall g : G, g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => (snd iv <= addr (g_self g) \/ addr (g_self g) + GZ_STATE_SIZE <= fst iv)
                    /\ Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr (z_allocs dblocks iblocks g)))
         (fp_of addr (noz g))
  /\ Forall (fun jv => addr (g_self g) + GZ_STATE_SIZE <= fst jv \/ snd jv <= addr (g_self g))
            (fp_of addr (z_allocs dblocks iblocks g)).
Proof.
  intros g Hs H. unfold gz_fp, gz_allocs, gz_owned in H.
  replace (g_size g =? 0) with false in H by (symmetry; apply Z.eqb_neq; exact Hs).
  assert (EL : fp_of addr ((buf_allocs (g_in g) ++ buf_allocs (g_out g))
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g)
               = fp_of addr (noz g) ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold noz, fp_of, msg_allocs. rewrite <- map_app. f_equal. rewrite <- !app_assoc. reflexivity. }
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
           :: fp_of addr ((buf_allocs (g_in g) ++ buf_allocs (g_out g))
                 ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                 :: (match g_msg g with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                 ++ z_allocs dblocks iblocks g))) in H.
  rewrite EL in H. cbn [ivs_disjoint fst snd] in H. destruct H as [Hself H].
  pose proof (ivs_disjoint_app_sep _ _ H) as Hz. apply Forall_app in Hself. destruct Hself as [Hs1 Hs2].
  split; [|exact Hs2].
  rewrite Forall_forall in Hz, Hs1 |- *. intros iv Hiv. split; [| exact (Hz iv Hiv)].
  pose proof (Hs1 iv Hiv). cbv beta in *. lia.
Qed.

Lemma in_noz_in : forall (g : G) pi, b_ptr (g_in g) = Some pi ->
  In (addr pi, addr pi + zlen (b_data (g_in g))) (fp_of addr (noz g)).
Proof.
  intros g pi E. apply (in_fp addr (noz g) (pi, zlen (b_data (g_in g)))). unfold noz, buf_allocs. rewrite E.
  left. reflexivity.
Qed.

Lemma in_noz_out : forall (g : G) po, b_ptr (g_out g) = Some po ->
  In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (noz g)).
Proof.
  intros g po E. apply (in_fp addr (noz g) (po, zlen (b_data (g_out g)))). unfold noz. apply in_or_app. left.
  apply in_or_app. right. unfold buf_allocs. rewrite E. left. reflexivity.
Qed.

Lemma in_noz_path : forall g : G,
  In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (fp_of addr (noz g)).
Proof.
  intros g. apply (in_fp addr (noz g) (fst (g_path g), zlen (snd (g_path g)) + 1)). unfold noz.
  apply in_or_app. right. left. reflexivity.
Qed.

Lemma in_noz_msg : forall (g : G) p bs, g_msg g = Some (p, bs) ->
  In (addr p, addr p + (zlen bs + 1)) (fp_of addr (noz g)).
Proof.
  intros g p bs E. apply (in_fp addr (noz g) (p, zlen bs + 1)). unfold noz, msg_allocs. rewrite E.
  apply in_or_app. right. right. left. reflexivity.
Qed.

(** A callee that keeps the handle's arrays (besides its stream's blocks) keeps [gz_mem]. *)
Lemma gz_mem_keeps_noz : forall (m m' : mem) (g : G) inp outp ni nxt start skip no how eof past rst ao K,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  g_size g <> 0 -> (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps usegs K m m' -> (forall iv, In iv (fp_of addr (noz g)) -> In iv K) ->
  gz_mem usegs addr dblocks iblocks m' g inp outp ni.
Proof.
  intros m m' g inp outp ni nxt start skip no how eof past rst ao K Hf (Hin & Hout & Huser & Hpath & Hmsg) Hs Hsrc HK HKi.
  destruct Hf as (Fi & Fo & _).
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (noz g)) -> n = Z.of_nat (length bs) ->
                u8arr usegs m (addr p) (gz_bytes bs) -> u8arr usegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hi En Hu. eapply u8arr_agree; [exact Hu|].
    eapply keeps_agree_iv; [exact HK| apply HKi; exact Hi| lia|]. unfold gz_bytes. rewrite length_map. lia. }
  split; [|split; [|split; [|split]]].
  - intros _. destruct (Fi Hs) as (p & Ep & ->).
    apply (T p (zlen (b_data (g_in g)))); [exact (in_noz_in g p Ep)| unfold zlen; reflexivity| exact (Hin Hs)].
  - intros Hol. destruct (Fo Hol) as (p & Ep & ->).
    apply (T p (zlen (b_data (g_out g)))); [exact (in_noz_out g p Ep)| unfold zlen; reflexivity| exact (Hout Hol)].
  - intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as (off & Es). rewrite Es in Huser |- *. exact Huser.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1));
      [exact (in_noz_path g)| rewrite <- zlen_app1; reflexivity| exact Hpath].
  - intros p bs Em.
    apply (T p (zlen bs + 1)); [exact (in_noz_msg g p bs Em)| rewrite <- zlen_app1; reflexivity| exact (Hmsg p bs Em)].
Qed.

(* ------------------------------------------------------------------------- *)
(* The relation after head writes                                            *)
(* ------------------------------------------------------------------------- *)

Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

(** [GzRFrame.gz_rel_hz] for a read handle whose pending input may stay ([s_ain] and [s_src] as [g]'s) and whose
    direct flag and stream may change (the stream's state at [g'] given before the writes, its blocks [g]'s). *)
Lemma rel_hd : forall m m' (g g' : G) nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                      nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0,
  gz_fields addr g inp outp nxt0 start0 skip0 ni no0 how0 eof0 past0 rst0 ao0 ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g' ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch (hz_iv addr g) m m' -> wmono usegs m m' ->
  rw_cells usegs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no ao to p1 p2) ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao ->
  (s_ain (g_strm g') = 0 \/ (s_ain (g_strm g') = s_ain (g_strm g) /\ s_src (g_strm g') = s_src (g_strm g))) ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> z_allocs dblocks iblocks g' = z_allocs dblocks iblocks g ->
  g_size g' = g_size g -> g_mode g' = GZ_READ -> g_mode g = GZ_READ ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         nxt0 start0 skip0 no0 how0 eof0 past0 rst0 ao0
         Hf Hmem Hz Hdisj Hrng Hmu Hwm Hhead' Hzs' Hf' Hain Eself Ein Eout Epath Emsg Ez Esize Emode' Emode.
  assert (Efp : gz_fp addr dblocks iblocks g' = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned. rewrite Eself, Ein, Eout, Epath, Emsg, Ez, Esize. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. intros [Hs _]. split; [rewrite <- Esize; exact Hs| left; exact Emode]. }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. rewrite Esize in Hs. rewrite Ein. destruct (Hfi Hs) as (p & Ep & ->).
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' p (zlen (b_data (g_in g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))).
        apply in_owned_in; [exact Hs| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hin. exact Hs.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (p & Ep & ->).
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' p (zlen (b_data (g_out g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_out g)))).
        apply in_owned_out; [exact (proj1 Hol)| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hout. exact Hol.
    - destruct Hain as [E0|[Ea Es]].
      + rewrite E0. intros Hc. exfalso. apply Hc. reflexivity.
      + intros Ha'. rewrite Es. rewrite Ea in Ha' |- *. specialize (Huser Ha').
        destruct (s_src (g_strm g)) as [off|bs off]; [rewrite Ein; exact Huser|].
        destruct Huser as (ua & Eni & Hb & Hsep & Hua & Hub & Ho & Hob).
        exists ua. split; [exact Eni|]. split; [| split; [rewrite Efp; exact Hsep| tauto]].
        pose proof (proj1 (Forall_forall _ _) Hsep _ (in_gzfp_self addr dblocks iblocks g)) as Hs0.
        cbn [fst snd] in Hs0.
        eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold hz_iv. cbn [disjoint_from].
        unfold gz_bytes, zlen, GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. rewrite length_map. split; [lia| exact I].
    - rewrite Epath.
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' (fst (g_path g)) (zlen (snd (g_path g)) + 1));
        try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)).
        apply in_owned_path.
      + rewrite <- zlen_app1. reflexivity.
    - intros p bs Em. rewrite Emsg in Em.
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' p (zlen bs + 1)); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
      + rewrite <- zlen_app1. reflexivity.
      + apply (Hmsg p bs Em). }
  split.
  { unfold gz_zstate in Hz |- *.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from (hz_iv addr g) (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply (owned_sep_hz addr dblocks iblocks g iv Hdisj).
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g')) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia|exact I].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. rewrite <- Ez. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
      + unfold hz_iv. cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. rewrite <- Ez. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

End Kit.

(** gz_look's frame back to stack. *)
Lemma pl_frame_stk : forall m lo sp j r1 r2 r3,
  stk usegs m lo (sp + -32) -> rw_cells usegs m (sp + -32) [CB 8 j; C8 r1; C8 r2; C8 r3] -> lo <= sp + -32 ->
  stk usegs m (sp - 32) sp.
Proof.
  intros m lo sp j r1 r2 r3 H1 H2 H3. pose proof (stk_release usegs m lo _ _ H1 H2 H3) as S.
  cbn [cells_size csize Nat.add] in S. replace (sp + -32 + Z.of_nat 32) with sp in S by lia.
  destruct (stk_split usegs m lo (sp - 32) sp S ltac:(destruct S as (S0 & S1 & _); lia)) as [_ S2]. exact S2.
Qed.

Definition GZC_INFLATERESET_U : Z := 0x19b68.
Section Look.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable init2_stack : Z.
Hypothesis Hsl : 64 <= stack_of FGz_look.
Hypothesis Hsm : 32 + cstack_of CMalloc <= stack_of FGz_look.
Hypothesis Hsf : 32 + cstack_of CFree <= stack_of FGz_look.
Hypothesis Hsi : 32 + init2_stack <= stack_of FGz_look.
Hypothesis Hsa : 32 + stack_of FGz_avail <= stack_of FGz_look.
Hypothesis Hse : 32 + stack_of FGz_error <= stack_of FGz_look.
Variable reset_stack : Z.
Hypothesis Hsr : 32 + reset_stack <= stack_of FGz_look.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis MALLOC : malloc_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis FREE0 : free_null_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis FRESH : gfresh_spec usegs gops addr.
(** inflateInit2 at its S form (GzReadCallsG.iinit2_specS, the stream 8-aligned), as
    gz_look takes it: at 1.4 the instance's inflateInit2 is IRealS's, which stores the whole inflate state
    and needs the stream aligned (iinit2_specS_P (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzI/IInitP.v)).  gz_look discharges the alignment from
    [law_owned_align] (gz_state is 16-aligned, [pl_A16]) and the stream's offset in it. *)
Hypothesis INIT2 : iinit2_spec usegs gops init2_stack addr zri i_tin i_tout iblocks env frame.
Hypothesis AVAIL :
  gz_avail_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis ERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
Definition ireset_spec_u : Prop :=
  forall (O : list (ptr * Z)) (S ni ai no ao : Z) (i : IS) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all ((S, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx ->
  owned_in addr (O ++ iblocks i) [(S, S + ZSTREAM_SIZE)] -> 0 < S ->
  (* strm is 8-aligned (inflateStateCheck's alignment trap at 0x19b5c), and the state's
     blocks are positive and apart from the stream (as GzReadCalls.iend_spec). *)
  S mod 8 = 0 ->
  Forall (fun iv => S + ZSTREAM_SIZE <= fst iv \/ snd iv <= S) (fp_of addr (iblocks i)) ->
  Forall (fun iv => 0 < fst iv) (fp_of addr (iblocks i)) ->
  call_contract usegs env frame GZC_INFLATERESET_U reset_stack (O ++ iblocks i) (gret gops (gi_reset gops i)) [] Kx (fun _ => O ++ iblocks i)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells usegs m S (zs_head ni ai (i_tin i) no ao (i_tout i) p1 p2) /\ zri m S i /\ a0 = wz S
       /\ kx_off addr (O ++ iblocks i) sp Kx)
    (fun i' _ m' a0' =>
       a0' = gzw Z_OK /\ iblocks i' = iblocks i
       /\ (exists p1' p2', rw_cells usegs m' S (zs_head ni ai (i_tin i') no ao (i_tout i') p1' p2'))
       /\ zri m' S i').

Hypothesis IRESET : ireset_spec_u.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rres := (rd_res usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rpos := (rd_pos usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma pl_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pl_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pl_call_ret : forall {X} (a : X) s Q ms, implM usegs (gret gops a) s Q ms -> evt usegs (Q a s) ms.
Proof. intros X a s Q ms H. rewrite gret_mret in H. exact H. Qed.

(** [gbind (gret a) k] is [k a] (stated with [k] abstract, so the conversion is cheap). *)
Lemma pl_gbind_gret : forall {A B} (a : A) (k : A -> @M St B) s Q ms,
  implM usegs (gbind gops (gret gops a) k) s Q ms -> implM usegs (k a) s Q ms.
Proof. intros A B a k s Q ms H. rewrite gbind_mbind, gret_mret in H. exact H. Qed.

(** gz_look once the buffers exist, auto-detect (direct <> -1, junk <> 0): gz_avail, then return what it
    returned on an empty input. *)
Lemma pl_model_avail : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g <> 0 -> g_direct g <> -1 -> g_junk g <> 0 ->
  implM usegs (gz_avail gops gfuel g) s
    (fun z s' ms' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ evt usegs (Q z s') ms') ms ->
  implM usegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Hnz Hd Hj H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  replace (g_direct g =? -1) with false by (symmetry; apply Z.eqb_neq; exact Hd).
  replace (g_junk g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hj). cbn [orb]. cbv beta iota.
  apply pl_implM_gbind'.
  eapply implM_mono; [exact H|]. intros [ga ra] s' ms' (Hr & Ha & Hev). cbn [fst snd] in Hr, Ha, Hev.
  cbv beta iota. destruct Hr as [Er|Er]; subst ra.
  - replace (0 =? -1) with false by reflexivity. cbv beta iota. rewrite Ha.
    replace (0 =? 0) with true by reflexivity. cbn [orb]. cbv beta iota.
    apply pl_implM_gret. exact Hev.
  - replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    apply pl_implM_gret. exact Hev.
Qed.

(** ... a later member (junk = 0), no input pending: gz_avail at the second site, then return what it returned on
    an empty input. *)
Lemma pl_model_avail2 : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g <> 0 -> g_junk g = 0 -> s_ain (g_strm g) = 0 ->
  implM usegs (gz_avail gops gfuel g) s
    (fun z s' ms' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ evt usegs (Q z s') ms') ms ->
  implM usegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Hnz Hj Eain H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  rewrite Hj, Eain. replace (0 =? 0) with true by reflexivity. rewrite orb_true_r. cbn [andb]. cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gbind'.
  eapply implM_mono; [exact H|]. intros [ga ra] s' ms' (Hr & Ha & Hev). cbn [fst snd] in Hr, Ha, Hev.
  cbv beta iota. destruct Hr as [Er|Er]; subst ra.
  - replace (0 =? -1) with false by reflexivity. cbv beta iota. rewrite Ha.
    replace (0 =? 0) with true by reflexivity. cbv beta iota.
    apply pl_implM_gret. apply evt_done. cbv beta iota. apply pl_implM_gret. exact Hev.
  - replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    apply pl_implM_gret. apply evt_done. cbv beta iota. apply pl_implM_gret. exact Hev.
Qed.

(** ... a 'G' handle's first look (direct = -1, junk = -1): the stream reset, GZIP, junk 0. *)
Lemma pl_model_reset : forall (g : G) (i : IS) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g <> 0 -> g_direct g = -1 -> g_junk g = -1 -> s_z (g_strm g) = ZInf i ->
  evt usegs (Q (reset_of g (gi_reset gops i), 0) s) ms ->
  implM usegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g i s Q ms Hnz Hd Hj Hz H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  replace (g_direct g =? -1) with true by (symmetry; apply Z.eqb_eq; exact Hd). cbn [orb]. cbv beta iota.
  replace (g_junk g =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite Hj; discriminate). cbn [andb].
  cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  rewrite Hz. apply pl_implM_gret. exact H.
Qed.

(** The pointer malloc returned, as C sees it. *)
Definition pl_pa (r : option ptr) : Z := match r with Some p => addr p | None => 0 end.

(** The handle once both buffers are allocated: [in], [out], [size = want], [avail_in = 0], [next_in = NULL]. *)
Definition pl_gb (g : G) (i o : ptr) (inb outb : list Z) : G :=
  set_src (SrcIn 0) (set_ain 0 (set_size (g_want g) (set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g)))).

(** What is left to show of gz_look with [size = 0] once both mallocs returned [pi] and [po]. *)
Definition pl_zcont (g : G) (pi po : option ptr) (s2 : St) (Q : G * Z -> St -> machine_state -> Prop)
    (ms2 : machine_state) : Prop :=
  match pi, po with
  | Some i, Some o =>
      implM usegs (gfresh gops i (g_want g)) s2 (fun inb s3 ms3 =>
        implM usegs (gfresh gops o (g_want g * 2)) s3 (fun outb s4 ms4 =>
          implM usegs (gi_init2 gops) s4 (fun ri s5 ms5 =>
            match ri with
            | inl is => implM usegs (gz_look gops gfuel (set_z (ZInf is) (pl_gb g i o inb outb))) s5 Q ms5
            | inr _ =>
                implM usegs (gfree gops (Some o)) s5 (fun _ s6 ms6 =>
                  implM usegs (gfree gops (Some i)) s6 (fun _ s7 ms7 =>
                    implM usegs (gz_error gops (set_size 0 (pl_gb g i o inb outb)) Z_MEM_ERROR (Some msg_out_of_memory)) s7
                      (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7) ms6) ms5
            end) ms4) ms3) ms2
  | _, _ =>
      implM usegs (gfree gops po) s2 (fun _ s6 ms6 =>
        implM usegs (gfree gops pi) s6 (fun _ s7 ms7 =>
          implM usegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s7
            (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7) ms6) ms2
  end.

Ltac pl_fail_tac H2 :=
  let u := fresh "u" in let s6 := fresh "s6" in let ms6 := fresh "ms6" in let H6 := fresh "H6" in
  let u' := fresh "u'" in let s7 := fresh "s7" in let ms7 := fresh "ms7" in let H7 := fresh "H7" in
  let g' := fresh "g'" in let s' := fresh "s'" in let ms' := fresh "ms'" in let Hev := fresh "Hev" in
  apply pl_implM_gbind'; eapply implM_mono; [exact H2|]; intros u s6 ms6 H6; cbv beta;
  apply pl_implM_gbind'; eapply implM_mono; [exact H6|]; intros u' s7 ms7 H7; cbv beta;
  apply pl_implM_gbind'; eapply implM_mono; [exact H7|]; intros g' s' ms' Hev; cbv beta;
  apply pl_implM_gret; apply evt_done; cbv beta iota;
  replace (-1 =? -1) with true by reflexivity; cbv beta iota; apply pl_implM_gret; exact Hev.

(** gz_look with [size = 0]: malloc twice, then [pl_zcont]. *)
Lemma pl_model_z : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g = 0 -> 0 < g_want g ->
  implM usegs (gmalloc gops (g_want g)) s (fun pi s1 ms1 =>
    implM usegs (gmalloc gops (g_want g * 2)) s1 (fun po s2 ms2 => pl_zcont g pi po s2 Q ms2) ms1) ms ->
  implM usegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Hsz Hw H. unfold gz_look. rewrite Hsz. change (0 =? 0) with true. cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gbind'.
  eapply implM_mono; [exact H|]. intros pi s1 ms1 H1. cbv beta.
  apply pl_implM_gbind'. eapply implM_mono; [exact H1|]. intros po s2 ms2 H2. cbv beta.
  unfold pl_zcont in H2.
  destruct pi as [i|]; destruct po as [o|]; cbv beta iota in H2 |- *.
  - apply pl_implM_gbind'. eapply implM_mono; [exact H2|]. intros inb s3 ms3 H3. cbv beta zeta.
    apply pl_implM_gbind'. eapply implM_mono; [exact H3|]. intros outb s4 ms4 H4. cbv beta zeta.
    apply pl_implM_gbind'. eapply implM_mono; [exact H4|]. intros ri s5 ms5 H5. cbv beta.
    destruct ri as [is|e]; cbv beta iota in H5 |- *.
    + apply pl_implM_gret. apply evt_done. cbv beta iota.
      unfold gz_look in H5. replace (g_size (set_z (ZInf is) (pl_gb g i o inb outb)) =? 0) with false in H5
        by (symmetry; apply Z.eqb_neq; cbn; lia).
      cbv beta iota in H5. apply pl_gbind_gret in H5. cbv beta iota in H5. unfold pl_gb in H5. exact H5.
    + pl_fail_tac H5.
  - pl_fail_tac H2.
  - pl_fail_tac H2.
  - pl_fail_tac H2.
Qed.

(** With no buffers, the in / out pointers in the head are free. *)
Lemma pl_fields_nobuf : forall (g0 : G) inp outp inp' outp' nxt start skip ni no how eof past rst ao,
  gz_fields addr g0 inp outp nxt start skip ni no how eof past rst ao -> g_size g0 = 0 -> s_ain (g_strm g0) = 0 ->
  gz_fields addr g0 inp' outp' nxt start skip ni no how eof past rst ao.
Proof.
  intros g0 inp outp inp' outp' nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9) Hs
    Ha.
  refine (conj _ (conj _ (conj _ (conj F4 (conj F5 (conj F6 (conj _ (conj _ _)))))))).
  - intros H. contradiction.
  - intros [H _]. contradiction.
  - intros [H _]. contradiction.
  - intros H. contradiction.
  - intros [H _]. contradiction.
  - (* at size 0 only the size-0 half speaks, and it names no buffer *)
    intros Hw. split; [intros H; contradiction| exact (proj2 (F9 Hw))].
Qed.

(** A fresh block: writable, its bytes. *)
Definition pl_blk (m : mem) (p : ptr) (n : Z) (bs : list byte) : Prop :=
  wr_at usegs m (addr p) n /\ bytes_at usegs m (addr p) bs.

Lemma pl_blk_munch : forall m m' p n bs W, pl_blk m p n bs -> munch W m m' -> wmono usegs m m' ->
  Z.of_nat (length bs) = n -> disjoint_from W (addr p) n -> pl_blk m' p n bs.
Proof.
  intros m m' p n bs W [Hw Hb] Hmu Hwm Hl D. split; [eapply wr_at_transport; [exact Hw| exact Hwm]|].
  eapply bytes_at_transport; [exact Hb| exact Hmu|]. rewrite Hl. exact D.
Qed.

Lemma pl_blk_keeps : forall m m' p n bs K, pl_blk m p n bs -> keeps usegs K m m' -> In (addr p, addr p + n) K ->
  Z.of_nat (length bs) = n -> pl_blk m' p n bs.
Proof.
  intros m m' p n bs K [Hw Hb] HK Hin Hl. split.
  - eapply wr_at_agree; [exact Hw|]. eapply keeps_agree_iv; [exact HK| exact Hin| lia| lia].
  - eapply bytes_at_agree; [exact Hb|]. eapply keeps_agree_iv; [exact HK| exact Hin| lia| lia].
Qed.

(** The model's bytes for a block: what memory holds there. *)
Lemma pl_gz_bytes_of : forall bs : list byte, gz_bytes (map (fun b => bv_unsigned b) bs) = bs.
Proof.
  intros bs. unfold gz_bytes. rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b.
  apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. apply Z.mod_small. apply bv_unsigned_in_range.
Qed.

Lemma pl_u8_blk : forall m p n bs, pl_blk m p n bs -> Z.of_nat (length bs) = n ->
  u8arr usegs m (addr p) (gz_bytes (map (fun b => bv_unsigned b) bs)).
Proof. intros m p n bs [Hw Hb] Hl. rewrite pl_gz_bytes_of. split; [exact Hb| rewrite Hl; exact Hw]. Qed.

Lemma pl_bytes_range : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map (fun b => bv_unsigned b) bs).
Proof.
  intros bs. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as H. unfold bv_modulus in H. cbn in H. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handles gz_look builds, on an explicit record (cheap conversions)     *)
(* ------------------------------------------------------------------------- *)

Ltac pl_rec g :=
  destruct g as [gself gx gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast glevel
                 gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [pl_gb set_z set_size set_src set_ain set_out set_in set_strm g_self g_x g_mode g_fd g_path g_size g_want g_in
       g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg
       g_strm s_src s_ain s_nout s_aout s_z b_ptr b_data] in *.

Lemma pl_gen_ok_g0 : forall (g : G) i o inb outb, gz_ok g -> g_size g = 0 -> gz_ok (set_size 0 (pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb H Hs. unfold gz_ok, out_live in *. pl_rec g. subst gsize.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj H20 (conj H21
         (conj _ (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - intros Hc. exfalso. apply Hc. reflexivity.
  - intros [Hc _]. exfalso. apply Hc. reflexivity.
Qed.

Lemma pl_gen_er_g0 : forall (g : G) i o inb outb, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some g) -> g_mode g = GZ_READ -> g_size g = 0 ->
  x_have (g_x g) = 0 -> gz_er (Some (set_size 0 (pl_gb g i o inb outb))).
Proof.
  intros g i o inb outb Hob H Hm Hs Hh g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _ & H14 & H15).
  pose proof (H10 Hs) as Ezn. clear H. pl_rec g. subst gsize gz.
  refine (conj H1 (conj H2 (conj eq_refl (conj H4 (conj _ (conj (or_introl eq_refl) (conj H7 (conj H8 (conj H9
         (conj (fun _ => eq_refl) (conj _ (conj H12 (conj Hob (conj H14 H15)))))))))))))).
  - intros Hc. exfalso. exact (Hc Hh).
  - intros Hc. exfalso. apply Hc. reflexivity.
Qed.

Lemma pl_gen_ok_g1 : forall (g : G) i o inb outb is, gz_ok g -> g_size g = 0 -> g_mode g = GZ_READ ->
  0 < g_want g < 2 ^ 30 -> zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  gz_ok (set_z (ZInf is) (pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb is H Hs Hm Hw Hi Ho. unfold gz_ok, out_live in *. pl_rec g. subst gsize.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  refine (conj H1 (conj _ (conj H3 (conj H4 (conj H5 (conj _ (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj _ (conj _
         (conj _ (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - intros _. rewrite Hm, Z.eqb_refl. cbv iota. lia.
  - intros _. rewrite Hm, Z.eqb_refl. cbv iota. lia.
Qed.

Lemma pl_gen_er_g1 : forall (g : G) i o inb outb is, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some g) -> g_mode g = GZ_READ -> x_have (g_x g) = 0 ->
  gz_er (Some (set_z (ZInf is) (pl_gb g i o inb outb))).
Proof.
  intros g i o inb outb is Hob H Hm Hh g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _ & H14 & H15).
  clear H. pl_rec g.
  refine (conj _ (conj H2 (conj eq_refl (conj H4 (conj _ (conj (or_intror eq_refl) (conj H7 (conj H8 (conj H9
         (conj _ (conj _ (conj H12 (conj Hob (conj H14 H15)))))))))))))).
  - destruct H1 as [E|(E1 & E2 & _)]; [left; exact E| right; split; [exact E1| split; [exact E2| lia]]].
  - intros Hc. exfalso. exact (Hc Hh).
  - intros Hc. exfalso. lia.
  - intros _. exists is. reflexivity.
Qed.

(** At gz_error's entry on the inflateInit2-failure arm: the handle with size 0 again. *)
Lemma pl_gen_rel_g0 : forall (g : G) i o inb outb m A nxt inp outp start skip ni no ti to how eof past rst ao
    (pad0 pad1 p1 p2 : list byte) pin pout (j' : list byte),
  g_size g = 0 -> s_z (g_strm g) = ZNone ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  u8arr usegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m (addr p) (gz_bytes (bs ++ [0]))) ->
  rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) 0
                        (g_want g) pin pout (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip
                        (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A (set_size 0 (pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb m A nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 pin pout j'
         Hs Hz Hf Hd Hr Hp Hm GH ZS ZZ.
  pl_rec g. subst gsize gz.
  exists nxt, pin, pout, start, skip, 0, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact GH|]. split; [exact ZS|].
  split.
  { destruct Hf as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj _ (conj _ (conj _ (conj F4 (conj F5 (conj F6 (conj _ (conj _ _)))))))).
    - intros H. exfalso. apply H. reflexivity.
    - intros [H _]. exfalso. apply H. reflexivity.
    - intros [H _]. exfalso. apply H. reflexivity.
    - intros H. exfalso. apply H. reflexivity.
    - intros [H _]. exfalso. apply H. reflexivity.
    - (* size 0, and pl_gb sets next_in = NULL (SrcIn 0) and avail_in = 0 *)
      intros Hw. split; [intros H; exfalso; apply H; reflexivity| intros _; split; reflexivity]. }
  split.
  { split; [intros H; exfalso; apply H; reflexivity|]. split; [intros [H _]; exfalso; apply H; reflexivity|].
    split; [intros H; exfalso; apply H; reflexivity|]. split; [exact Hp| exact Hm]. }
  split; [exists j'; exact ZZ|].
  split; [exact Hd| exact Hr].
Qed.

(** At gz_avail's call after inflateInit2 succeeded: the handle with both buffers and the inflate state. *)
Lemma pl_gen_rel_g1 : forall (g : G) i o bsi bso is m A nxt inp outp start skip ni no how eof past rst ao
    (pad0 pad1 p1' p2' : list byte),
  g_size g = 0 -> g_mode g = GZ_READ -> x_have (g_x g) = 0 ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells usegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                        (g_want g) (g_want g) (addr i) (addr o) (g_direct g) how start eof past (g_level g)
                        (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) is -> i_tin is = 0 -> i_tout is = 0 ->
  u8arr usegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m (addr p) (gz_bytes (bs ++ [0]))) ->
  pl_blk m i (g_want g) bsi -> pl_blk m o (g_want g * 2) bso ->
  ivs_disjoint (gz_fp addr dblocks iblocks
                  (set_z (ZInf is) (pl_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
    (gz_fp addr dblocks iblocks
       (set_z (ZInf is) (pl_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A
    (set_z (ZInf is) (pl_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
Proof.
  intros g i o bsi bso is m A nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
         Hs Hmd Hh Hf Hli Hlo GH ZS Hz Hti Hto Hp Hm [Hwi Hbi] [Hwo Hbo] Hd Hr.
  pl_rec g. subst gsize.
  exists nxt, (addr i), (addr o), start, skip, 0, no, 0, 0, how, eof, past, rst, ao, pad0, pad1, p1', p2'.
  split; [exact GH|]. split; [exact ZS|].
  split.
  { destruct Hf as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj _ (conj _ (conj _ (conj F4 (conj F5 (conj F6 (conj _ (conj _ _)))))))).
    - intros _. exists i. split; reflexivity.
    - intros _. exists o. split; reflexivity.
    - intros _ H. exfalso. exact (H Hmd Hh).
    - intros H. exfalso. apply H. reflexivity.
    - intros (_ & Hw & _). exfalso. cbn [g_mode] in Hw. rewrite Hmd in Hw. unfold GZ_READ, GZ_WRITE in Hw.
      discriminate Hw.
    - (* a read handle *)
      intros Hw. exfalso. cbn [g_mode] in Hw. rewrite Hmd in Hw. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw. }
  split.
  { split.
    - intros _. exact (pl_u8_blk m i _ bsi (conj Hwi Hbi) Hli).
    - split.
      + intros _. exact (pl_u8_blk m o _ bso (conj Hwo Hbo) Hlo).
      + split; [intros H; exfalso; apply H; reflexivity|]. split; [exact Hp| exact Hm]. }
  split; [split; [exact Hz| split; symmetry; assumption]|].
  split; [exact Hd| exact Hr].
Qed.

(* ------------------------------------------------------------------------- *)
(* Allocation lists                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma pl_forall_perm : forall {T} (P : T -> Prop) l l', Permutation l l' -> Forall P l -> Forall P l'.
Proof.
  intros T P l l' Hp H. rewrite Forall_forall in H |- *. intros x Hx. apply H.
  eapply Permutation_in; [apply Permutation_sym; exact Hp| exact Hx].
Qed.

Lemma pl_disj_perm : forall l l', Permutation l l' -> ivs_disjoint l -> ivs_disjoint l'.
Proof.
  intros l l' Hp. induction Hp as [| x l l' Hp IH | x y l | l l' l'' H1 IH1 H2 IH2]; cbn [ivs_disjoint].
  - tauto.
  - intros [Hx Hl]. split; [eapply pl_forall_perm; [exact Hp| exact Hx]| exact (IH Hl)].
  - intros [Hy [Hx Hl]]. inversion Hy as [|y' l0 Hyx Hyl]; subst. cbv beta in Hyx.
    split; [constructor; [cbv beta; lia| exact Hx]|]. split; [exact Hyl| exact Hl].
  - intros H. exact (IH2 (IH1 H)).
Qed.

Lemma pl_disj_app : forall l1 l2, ivs_disjoint l1 -> ivs_disjoint l2 ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) l1) l2 -> ivs_disjoint (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 H1 H2 H12; cbn [app ivs_disjoint] in *; [exact H2|].
  destruct H1 as [Ha H1]. split.
  - apply Forall_app. split; [exact Ha|]. rewrite Forall_forall in H12 |- *. intros b Hb. specialize (H12 b Hb).
    inversion H12 as [|? ? Hba _]; subst. cbv beta in Hba |- *. lia.
  - apply IH; [exact H1| exact H2|]. eapply Forall_impl; [|exact H12]. intros b Hb. inversion Hb; subst. assumption.
Qed.

Lemma pl_rw_cells_app : forall m A cs1 cs2,
  rw_cells usegs m A cs1 -> rw_cells usegs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells usegs m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)].
  pose proof (cells_bytes_length cs1 W1) as L1.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

Lemma pl_cells_recast : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

(** The z_stream's private 64 bytes as gz_look writes them (zalloc, zfree, opaque among them). *)
Lemma pl_split64 : forall m a j, rw_cells usegs m a [CB 64 j] ->
  exists zm zst za zf zo zr, rw_cells usegs m a [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr].
Proof.
  intros m a j H. pose proof H as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  exists (le_bytes_to_word (firstn 8 j)), (le_bytes_to_word (firstn 8 (skipn 8 j))),
         (le_bytes_to_word (firstn 8 (skipn 16 j))), (le_bytes_to_word (firstn 8 (skipn 24 j))),
         (le_bytes_to_word (firstn 8 (skipn 32 j))), (skipn 40 j).
  eapply pl_cells_recast; [exact H| |].
  - cbn [cells_wf cell_wf]. repeat split. rewrite length_skipn. lia.
  - cbn [cells_bytes cbytes]. rewrite !le8_le_bytes_to_word by (rewrite length_firstn, ?length_skipn; lia).
    rewrite !app_nil_r.
    replace (skipn 40 j) with (skipn 8 (skipn 32 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 32 j) with (skipn 8 (skipn 24 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 24 j) with (skipn 8 (skipn 16 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 16 j) with (skipn 8 (skipn 8 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    apply firstn_skipn.
Qed.

(** A handle with no buffers and no stream state owns its block, its path and its message. *)
Lemma pl_perm_allocs : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone ->
  Permutation (gz_allocs dblocks iblocks g)
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]).
Proof.
  intros g Hs Hz. unfold gz_allocs, gz_owned, z_allocs. rewrite Hs, Hz.
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite app_nil_r.
  apply perm_skip. apply Permutation_cons_append.
Qed.

Lemma pl_fp_nobuf : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone ->
  gz_fp addr dblocks iblocks g =
  (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
  :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) :: fp_of addr (msg_allocs g).
Proof.
  intros g Hs Hz. unfold gz_fp, gz_allocs, gz_owned, z_allocs. rewrite Hs, Hz.
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite app_nil_r. reflexivity.
Qed.

(** The footprint of a handle whose message was replaced (gz_error), from the old one's. *)
Lemma pl_fp_msg : forall (g0 g2 : G),
  g_size g0 = 0 -> s_z (g_strm g0) = ZNone -> g_size g2 = 0 -> s_z (g_strm g2) = ZNone ->
  g_self g2 = g_self g0 -> g_path g2 = g_path g0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g0) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g0) ->
  (forall p bs, g_msg g2 = Some (p, bs) -> 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
      /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                ((addr (g_self g0), addr (g_self g0) + GZ_STATE_SIZE)
                 :: fp_of addr [(fst (g_path g0), zlen (snd (g_path g0)) + 1)])) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g2)
  /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g2).
Proof.
  ltac2:(KReplay.run1z (kr_t_UPLook ()) [] "#'15p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000p,3ptrp,2DSp,2ISO3S10Q10g001>S11g001XS12g0026S13!sV3f1O4g003DS14O3Q!sW$3b!sv-2S15g0050S16!s=,g006;S17!su42O4O3g007I!sj18!t'$Q12Q!tR62O4Q!tM&Q15Q!t7/Q!t263O!sR$!sy%!sD%g008WS19!sR44O4Q!s=65O!ud+9eS1:!sl+:ES1;Q12O1O2S1<g00:eS1=!sg7Q!s=66!uu&<3S1>g00=FS1?!sL3p,4addrp,7dblocksp,7i!s0%f7O7O1g00>RS1@Q1:!vP$2O2S1AQ1Ag00?3S1Bg00?NS1CQ14g00?jS1D!sO%f0O3S1EO2Q1Cg00@GS1F!s@/Gg00@dg00AAS1Hg00A_S1Ig00BDS1JO1O1S1KQ!s@$BiS1LQ!s%0!sG$!s$%S1MO1S1NO2S1OO2O2i202ivpB0120S1PQ!umQ8O7O!y-&Q!wF&!wd%CNS1QQ1<O1S1Rg00D0S1S!w=4:!{'$E=S1TQ!w{$E_S1U!sv1f1f0O4O2S1VO3Q1BQ!v]$!tc&f!x_&W!s?%g00F?S1XQ1X!sG-g00F\S1YQ12f1O2O2Q1H!v3%2Q1OO2S1ZQ1@Q!wp'GhS1[g00HBS1\Q!ss03O1Q!sn%2!sn1S1]Q!x,%\Q1G!sU-O2O2!v{'^g00H^S1_!t9$U!xN%!sR&!{S7<O4S1`O1S1a!tU$ag00I>S1bO2!vV$JSS1c!s\'!sl&_Q!{{'!z=&dQ!vo,2Q1D!ws3=!tE9eO3S1f!tE$Y!s_$F!s_3eO3!ux1g!tc$K_S1hQ1dO1S1iO3!s$&!u|$1000i212bspB1121i221p!s1$2g00L?S1j!t,$AO1S1k!zHR:O7Q1kQ1>f0O1i231l!w=$3f2Q!w7L:O4O1S1l!um$lQ!w/%!se;!vhF:O4S1mO3O1S1n!s{$n!vp?m!vp1!tK%!xO1g00L[S1o!u18!w1$S1pg00MlS1qf:f8f7O3O6Q1>Q1pO1Q1jQ!vxT;O7S1r!s^$!|3%P!#4B$s!w#U;O4S1tO1S1u!v#$u!w&e!sy$v!w&%w!s{$w!w&?v!w&EQ!v}6;!v},xQ1qf;f9f8!vx%!v2&Q1xO3g00OES1y!vK$x!s+$B!zQ&Q1s!~h&3Q1y!te'`!s/'B!wi$!u|7!sc%X!s40!vS@fO1S1z!u{$zQ1g!uYK<O4O3S1{O3S1|O3S1}O1!uT-}O3!u6&2Q1yQ1<Q1e!s+$!u0=!xp7=!|q%~!tm$~!u@&S20!xpJf0!xX$21Q1XQ!s+%!xX9!sO$!xW4{!x1$22!uP/22!uP/B!#8X'Q1[Q1\Q!#<v&Q20O3!#82,Q!#=Q&!s?$!#<8$42j!#<8$4Q1|!#:K%!st:!{QW=O4S23!uw%4!uw$4!{Q>!sP$!ux2S25!u;;5!#7L&!u5%{O3!xF${!#;l$!xS-!wr+25!vo+6!vo06O3O2f1!urM!y=5?!y=$27!u\$7!y=+8!u4;8!u41!#3T[>O4S29!w%%:!tK$:!w%?9!#3TX>!#3T&!y8s@O4S2;!u5%<!u5$<!u5?;!y87=!w&;=!w&1!u]E?O4O3S2>!ya%2>!ya%!y']A!y'%?!uO$?!y'+@!u#;@!u#11Q1kf1!y3^BO4S2A!v|%B!tS$B!v|?A!v|7C!vWGB!vW%DO3S2E!y<&!#6bMC!vF%F!tq$F!#<QdCO4S2G!un%H!s{$H!un?G!{{62D!#3/$I!#3//IO3O2S2J!#DI$f1!wj%Q1h!#D2$2K!#3p&=!vTG@!|d%S2L!#QH%kQ!sh+!umWAO4S2M!um%N!um$N!um?M!~jYA!xZ%OO3S2PO3!#C$%2K!v#$;Q1Ap-0f0g00OcS2Qg00P?S2Rn1011230002!s%$!s#$i251e!{T$5S2Sg00P\S2TQ2Ef0O6Q2Rg00Q8S2UQ2Jf0O2i262H0pB2126i271H!sa$7f0O1!s0%!vW$k!}_VF!z?%V!vS$V!}_+WO3!}T+f1O3S2X!}l&F!s;/Y!}y-W!}y%!#3<^H!t[%Z!t[$Z!t[+[!#3<:[!#3<-f1!yb+!y_$f3f2O3S2\!yn^HO4S2]!yn%^!td$^!yn?]!ynYH!#9Z+!u5-4f!|0$_!u5^IO4S2`!u5%a!u5$a!u5?`!u5YI!u5'g00QWS2b!u:$k!{|+Q1kf0f5f0!{p2122123!{k'c!um&5f!|s$d!um^JO4S2e!um%f!um$!#R|>2e!umYJ!~l%gO3!}j$!#:R$4Q2gO3Q!uz&A!uz-Af0f7f1!uz@h!uz&6f5O3S2i!uz^KO4S2j!uz%k!uz$k!uz?j!#;G6l!u}GK!xl%f1!uz&Af6Q2l!{2&Af7!u4XLO4S2!#T<$2n!u4$!#T<>2!#T<5O3f0!tQ&8!tQXMO4S2o!tQ%p!tQ$p!tQ?o!tQ7Q1y!x-[NO4S2q!tM%r!tM$r!tM?q!{&7A!zS&9!x6GO!#=%&s!tk31Q1RQ!#aH5QO4Q!#`w'!#`d$!#`''^!#A9LS!#8C$t!u[$t!#8C'uQ!#^o6!#^aTSO4S2vO3S2!#Vk>2!#Vk1S2xO4Q!#^T6!#^N$!#^I$S2y!#;+UQ!ug%z!ug$z!ug+{O3S2|!#<d+2O3S2}!#<d1!s;$~!#;I,{O3S30!#<g$!#EQPR!tU$31Q1XQ3!#WO&S32!#3{]RO4S3!#RT$34!s~$!#RT>3!#RT635!zkGQ!#[&'3!#R-/36O3O2i283HAP!wj$8i292Hm!s2$9!x0'!#V>$!|&$8!t=GN!#5:%0Q2sQ!#[y%!s\EP!~a%k!vV3!|^;R!|^iT!xF%7!wF$!#T>'38!|^jTO4S39O3S3!#Su>3!#Su1S3;!|^F!|[332!#E],Q35!sz%!sG/5!sG02!#EY&!#XR-u!vY:2wO1S3<!vE$<Q2x!vE%!#L,GRO4O3S3>!z@%?!z@0?O3!uQ$128!z3'0123Q!#31'!~B-!|sXQO4S3@!|s%A!u4$A!wO?@!|s7B!vh5BO3Q!#3O&!#b$'!#T6/38!vh:3:O1S3C!tZ$CQ3;!t2%D!vhGT!vh%E!vh%F!#SGTU!{T%G!tK$G!#SGdUO4S3H!v|%I!s{$I!v|?H!#<f5!uD'J!y-0JO3O2S3K!#SG%F!#RU2!#6w'35Q!yp'!#R|5!{5+!zhIS!v~%M!sv%N!#Qk-2SQ2TQ3F!#Q$%Q2UQ3Kf0O2!#Pu$!#Pp:!#w{%Q!#Ow$CQ2YQ!#z<$S3O!ue+f1O3S3!yW&Q!#NA<!x>5Z!x>%Q!wA$Q!x>eZO4S3R!x>%S!s{$S!x>?RO!#J&WZ!#:-&!ww,_!ujM[!uj%T!tm$T!uje[O4S3U!uj%V!s{$V!uj?U!ujY[!uj-!#OZ'2cQ!#Ny<!up5\!up%W!ts$W!upe\O4S3X!up%Y!s{$Y!up?X!upY\!#GQ%3Z!#Ob13Z!#Ob-2hQ!#O%<!v&5]!v&%[!u,$[!#=N'!#We^]O4S3!#We$3^!s~$!#We>3!#WeY]!xw'!#Oj/3\!#Oj>!uu5^!uu%_!tu$_!uu&!#O+@!sk5_!sk%`!sk$`!sk+!#NF:!sg5`!sg%a!sg$a!zO+!#M`,!wS\aO4S3b!wS%c!t-$c!wS?b!wSYa!#G@+dQ!#78-;!#<JTd!v'%e!t{$e!}TedO4S3f!ux%g!s{$g!ux?f!#@H6h!u{Gc!#;<$i!u~%j!#<v/j!#J@$:3Hr!#EL$:i2;3HrA!s3$;!#JA8!ui\`O4S3k!ui%l!ui$l!ui?k!xcY`!}8+0Q3d!#Kh&!u'\bO4S3!#Yt$3n!u'$!#Yt>3m!u'Yb!u'%!#?;/!#G?<9!xS81S3o!to$o!#6-'p!t\%C!#FY,pO3!#@2%Q3P!{kSe!t5%q!t5$q!{keeO4S3r!v{%s!s{$s!v{?r!{k7t!v~Gd!{k%u!{k%v!{k0v!#Kk':!{]'!$-l$!wOWb!v@%w!uC$w!wO+x!wO5x!wO,!#K&+!vh\cO4S3y!vh%z!tK$z!vh?y!#Hy6i!zA%!#L_8!tcWfO4S3{!tc%|!tc$|!tc?{!xM7}!xMGf!xM%~O3S40!#8&Tg!w{$41Q1XQ41!{=egO4S42!un$43!s{$3!un>!sP$!wS4~!zi$44!zi/44O3O2S45!#MN%0!#MN3hQ3uO3S46!#MC4!|7Ie!vh$47O3S48!#M8440!#M8,45!#M8C3OQ!#LhE!vqFlO4S4!$-_$4:!vq$!#Yh>4!$-_YlO!#t'0!#sw_mO4S4!$-S$4<!u%$!$-S>4;!u%Ym!u%+!#K>H!u/FnO4S4=!u/%>!u/$>!u/?=!u/Yn!z$%?!#JU14?!#JUK!uAFoO4S4!#[f$4A!uA$!#[f>4!#[f64B!uDGoO!#rX44BO!#rX`pO4S4C!u4%D!u4$D!u4?C!u45!#rXcqO4S4E!tQ%F!tQ$F!tQ?E!tQ7!#rX]rO4S4!$19$4H!tM$!$19>4!$1961!#rXOs!x6%S4I!#=+ftO4S4J!u5%K!u5$K!u5?J!|XYt!|X%L!u/%M!#],,}!#?[$2~!#?P'!#;_Pv!#;_$N!u1$N!#;_dvO4S4O!v-%P!s{$P!v-?O!}E7Q!v1Gu!v1%R!v1%S!#<3/S!#<3$Ti2<3Hr!#p$$<!#D-'!#ozWr!~\&0Q4I!#K8%4LQ1k!yZguO4S4!#]W$4V!vR$!#]W>4!#]W5S4WQ!v%%!#FR54Q!#Eq34Q!#Eq,!yGQw!yG%X!tv$X!yGewO4S4Y!us%Z!s{$Z!us?Y!|OYv!#<2&S4[!yA0[O!#J9&!y7+0123Q!|s/!vh,W!vh5W!vh-S!xI7Q1Rg00R4S4\Q1Rf0O!z6%!#uj7vO4f0O3Q1QQ1<!sM=x!sM%!v{31Q1Rf3!#vSf}!xS%]!wV$]!#LR&4^!w15!#vSW}O4S4_O3S4`!xZ?_!xZ1S4aO!#vSF!{6Q{!ua%b!ua$b!ua$S4c!{9`{O4S4d!{9%e!s~$e!u]?d!{93S4f!{<7!y&%;!$b`$4gf2!$d?,!sr'gf0!wZ5f!$VL+!z=%!t9+!vm%S4hi2=2p0n200112=0001!$6k%1Q1ii2>1x!$70$>000210!sJ$!|_'i!|_0i!|_+9i2?2E!$#r$?f1!u4$:!zr7!{I7zO4Q1TQ1<f0O2!{Q9!sF&!v[$!{Ydp+01@!xy%j!wy$j!#51'!{Yg!t,&S4kO!#P7?!#^P2!{VR4!ug;4`O1S4l!uP$lQ4a!uP9!ye62Q4h!y,7!xk'm!xk0m!xk,!xe&0!x_K}O!$+=$!xX=Q!$pN34f3O4!xml!$Pk$4n!vC$n!#5K'o!xpmCO4S4pO3S4q!xs?p!#5N2r!xvFf0f3f2Q4\!vN>3f2O4O2O2O!$su43O!$^M&CQ1]Q1OO!$Kb4!$s7-4O!$s7&!$,[%!t},s!$s754!#51$pB01!$dA<!w]8!$Xj$4t!w]$t!}LtAO4S4u!}LAu!}LB!vk44!vk-4s!vkE5!vk+4O2S4v!t</!vk65!vk\B!vk%w!vk$w!vktBO4S4x!vkAx!vk@!#4}0o!#4}:qO1S4y!u<$yQ4r!u<If5!sW$v!tK:S4z!#4{/zO3O2f0!xH16!|5/!x1/7!x1+6O!$|w4!xl@8!sa+7!|Y3{!xl68!xl\E!xl%|!u}$|!xltEO4S4}!xlA}!xlECQ4{!vSE9!vS+8O2S4~!|AB9!vS\!$[9$50Q1XQ50!vStFO4S51!vS@51!vS>!#FnQp+01G!uH%2!uH$2!#O%c!sy&S53O3O1S54!s~$!$FI>53O!#O+E!}u49!zv$~!}u;55!}u/55!}u-!yO/:!yO+9!}_S<!sa+;!sa3!z/4<!z/\I!we%6!ve$6!z/tIO4S57!z/A7!z/@!v@>=!v@+<!v@D=!v@1!#t:@!vH8L!vH%8!vH$8!#C8&59!{2aLO4S5:!{2%;!t%$;!vJ?:!{25S5<Q2K!zS%=!}YXM!uP%>!tM$>!}YhMO4S5?!uM%@!s~$@!uM??!}YX?!sy+f>!yX<S5A!}`0AO3O2S5B!#uJ:!vQIJ!vQ%!~L$5C!vQhJO4S5D!vQ%E!s~$E!vQ?D!vQ6!xu'FO3!uMYK!uM%G!tM$G!uMhKO4S5!$I'$5I!s~$!$I'>5H!uM>JO!#y735=!#y7,5B!$GID!#3L4B!#3L'A!#3L1!$pf&2Y!sR-O2!#7^AD!sv+C!#4DCD!#4D-!$p3,!$HdMp+01!$[u$5K!v}$K!w}hRO4S5L!w}%M!s~$M!w}?L!w}<O!$HDUp+01!$bY$5N!tJ$N!uJhSO4S5!#mE$5P!s~$!#mE>5O!uJ?!$G|Yp+01!$[K$5Q!tP$Q!uPhTO4S5!$M`$5S!s~$!$M`>5R!uP:S5T!#|,15T!$G\\p+01!$UY$5U!tb$U!#;{'V!ueaUO4S5W!ue%X!t%$X!ue?W!x7<!#|N/5VO!$G<Np+01V!uU%Y!tR$Y!uU&!$G?Qp+01W!sn%Z!sn$!$|K&O!$GBLp+01X!sj%[!sj$!$Kj&!se$!$GEbp+01YO4S5\!w9%]!t1$]!w9?\!#7m=^!#646L!#64'K!#640S5_!#7/5L!#7/EN!sy+MO2S5`!#72AN!#72-S5a!$HdUp+01!$S=$5b!vB$b!~<h\O4S5c!wB%d!s~$d!wB?c!#DR6e!#B-E!#6j$`!#B#;f!#B#/fO3O2i2@4Hpf'pB112@i2A3Hpa!s3$A!$H|p!{H&S5g!u~%h!tz$h!u~?g!~U=0Q5^!$HYbp+01ZO4S5i!t`%j!t`$j!t`?i!t`:!#@$9M!{#+L!#?02!$D1Lp+01!$][$5k!tp$k!#7+'l!t]%!$h8,5lO3!tL-!|qDO!tp+NO2S5m!|qBO!|q1n!#A$$!|qT!$Z+$5o!uE$o!|qh]O4S5p!x7%q!s~$!#jS>5p!|q7r!|qFO!t&$m!|q<s!|q0sO!#oH&@!|b'!$J%$!wP$5_!xvS!$f?$5t!tS$!$}e'5u!xv5u!xv,!#6i05a!w/a[O4S5!%U~$5w!tV$!$~9>5v!}z<!t^'n!#T{B!tfI^O4S5x!tf%y!tf$y!tf?x!xo7z!#A{%{!{<X!$^^$5|!tK$|!{<h_O4S5}!uK%~!s~$~!uK?}O!#T4VQ!sy+fP!se0!{@060!{@/60O3O2S61!#T4:5e!vj%62!#R%45r!sB&3!#Ov5{!#Ov,61!#OvVT!#5&'SO!#OvBT!#5zEV!sv+UO!#OvBV!#5w-!#OvG!xwIdO4S64!xw$65Q1XQ!s+%!xw:!sP$!}+;!$KOcp+01eO4S66!t^%7!t^$7!t^?6!t^=!$K+jp+01fO4S68!td%9!td$9!td?8!td:!%>q0K!$J^mp+01gO4S6!#ag$6;!ts$!#ag>6!#ag66!#ag$!#Lk/6<O!$J;_p+01hO4S6!$Ng$6>!ti$!$Ng>6!$Ng5!$J>bp+01iO4S6!#bY$6@!tT$!#bY>6!#bY5O!$JA]p+01jO4S6!%WG$6B!tP$!%WG>6!%WG5!tK$!#Nu%!#5B$C!#3j?_!#3j'^!#3j0S6D!#3m5_!#3m-!zMalO4S6!$NO$6F!ub$!$NO>6E!~$<S6G!uP&6D!$JH%\Q2~!u%2!#<FUnO4O1S6H!tk$HQ1bO2S6IO4S6J!uqanO4S6K!uq%L!t+$L!uq?K!uq3S6MO4S6N!#<RE!$?`+f_O2S6O!xP/P!#<X1Q!#<X/Q!#<X$Ri2B3Hp!%x6$B!#E&'!#N`4!#4p$Q6C!#M6%!%XQ%!z;>`O1Q6O!z41S!z46`!z4mmO4S6T!wA%U!wA$U!wA?T!#5[6V!#:q'!z4%S!#Gt+6NO3S6WO!#G;0!s<%X!uE2!zPVo!zP%Y!u/$!#[|$S6Z!#CsboO4S6[!v2%!wh$!s+%!v2;[!zM5]!#CvG!%Ve+f!#YI/S6^!zG2_!zG0_O!#L;&!z=+0123Q!~V/!wH,VO!#KZ26V!#KZ+!~l&g00RNS6`!wJ$!z`16Z!%\E-6Y!z8+4S6!#L1&6N!w89!{8$!{F2P!yK%b!#75%cO3S6dO3S6e!tK7!&,\-Q6\!tK/fQ!sc%g!s^6!tB,aO1Q6^O!#DR6a!|U-4S6h!t`&iQ2QO2S6jO2S6kO!$q|36JQ6d!{V$6`Q6eQ6kg00RiS6l!sD$aQ6NQ6cg00SJQ1KQ1NO2S6m!$Pc&KO2S6n!tW$4!sB$!s?'OO!$=u%S6o!s/'p!sN'!s\$qQ2Qg00T2!s}%f1O3pB!%dV$C2Ha!u>$CS6rQ!sP$!sa'!s~+!yB$CS6sf1Q4\g00TVg00U<!t/'O2Q6neO1S6tQ6o!yB&!s%&hg00U]S6uO1Q1;Q6uO1g00VIS6v!yh$vQ12g00VgS6wQ!$:n$f2g00WES6x!|6$O4f1Q!sC%3!xp%yg00WcS6z!sF$g00XAS6{g00XeS6|!s;'YPS6}g00YoS6~Q6~g00ZOS70g00ZoS71Q!sQ&Q6}Q!sG$Q!sB$[SS72!sB:\7S73!u#%\bS74!s1%]ES75!uc$JO2S76Q!s4&I!}L'77O3S78g00]hS79!sF'L!sF+!&7c$^OS7;O7S7<Q!tP9Q!tK$Q!tF$Q7:!s/'!t<+!t?&!sy$=g00^oS7>!sC$!#3#'7?!z>$79Q76O4Q!t>%@O7S7Ag00_RS7BQ6~O1Q7AO8g00`4!tW+70O2S7Cg00`Vf0f2!xy%aHS7Dg00ahS7!|6$1Q!s6$bHf0f2O2Q7EO3dg00c!t{$14f1O3O4S7Fi2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x!#PJ$Gi2H4__x!}9%Hi2I4__x!%`w$Ii2J4__x4!s4$JS7G!zP1!~E&f0f!v/$Hf2O2S7I!s<&2Q1Xf3!#7;/7Jf!%I/%!sa'1!sZ%Kf!#5w&!sY$Xf4!s^/!t,%LO2S7M!|V-G!s+$H!s+$I!s+$JS7Nf0!#8t:!#9`722O4S7OO3O2S7P!#:D;!sH$1S7QQ1b!#;V?22O4O1S7Rp+01PO5i2K7__arith!wD$Ki2L6__sat4!s6$Li2M!s6%3!s6$M!s<%!#6z&IQ!#=P&6XQ6H!vd%SeQ7SeQ!#5C+bQ2KQ6mQ6pQ6rQ6sQ!#3E6Q!#3@-Q6yQ!~T&Q6{!|19!~68!|_H!|e+=O3Q7?!|54TQ7<O7Q!|0/Q7CQ7F!{$%!zt%!zk%!zc%!z[%!zS%!zK%!zH8!z5$f!#>I/f!|z$UQ7IO2Q!yUC!yR'fcO2S7V!#:C&dO1Q1bQ7RfGO5!x4%!wl%!wx9!#>6+bO3S7!#BX3!s<$!x<,YeQ7Yeg00cSS7Z!xA%O2O6O6Q6`Q6gQ6j!xY'f!xY~!xY7T!x\H6!s/'7!xZ$O3S7[!x_$:!x_+\!x\/!t;:\Q7@O7!xxe7U!#4E&Q1Xf1!#4/0]!&GK&!#4/'!#4Y%!sK/^!yY$7L!#=L/!yE9!y;17PQ7Qf4!y;EMQ!y,'7XQ6L!tE%_eQ!s&$!xr%fO2!xp&iQ2Q!s<'hO2Q2TO4O4O4!y+&1P!#AE$!y+=!x~3!#>n$wQ!&JQ$f1Q!#>^'S7`!yBBg00d4S7a!~zV!#</$4O2g00dXS7b!~q/c!scB8Q7bg00e?!sq-K!sq$ebQ1MO1O3S7d!su&O7S7e!z/,e!ykIS7f!vP'!$VS%!#3C$gQ1CQ7H!$ql-!sC$1O2S7h!sC$K!sC&!yF5S7if0!#3D%~O3!y/=!$oY36!$zP%!$oY,6JO!$oY&e!xl-NQ6c!xlL!xPDQ!xK;!wiC[Q7bQ!wJ0j!wJ,j!wJKk!wJ,!w@&]!w@-!w6&^!w6>lf0!}?&k!w6G!#<N$CQ6X!vx6!#6l@!vxU!#6LE8!#;w%!vi-!vd+!s};c!w-0!w0I!u;'CQ1X!{D$!#5X&!$NK$7h!{O,!wB$CQ7J!w<3!wB2!#5f2fYf]O4!wIE!#5b$CQ7!wI,!#5E$1PO2S7mO6!s$$4Q6R!&3Q$B!s+$@f:f0O6i2N2H1!sz$N!s>$6f9f0O6!s8$!#p9/2126!s0,!s@'f9f2O!#Fo$7i2O2_!#9T$O!t8-!sD%>f3f2!&[@$n2002!&%T$0102014112>!s7&00Q1k!#\q%0Q6!$V$X!%Vd$7n!wd$n!#v?05z!#X$E!$=d+f!#]e/!#W}07o!#W}-7o!#W}%!#_0&3Q62O1f0Q4\Q1kQ63O2!v]&7!wI%!s+$A!wO%!wI^2!#SO%!s~2!wCd!$GL$!wC-!$QX'5<!vbF!#l`+f=!vb>p!vb0p!vb45F!vb-5J!vb,i2P3Hpf!sM$Pi2Q3Hp!#NT$Q!u`$2n2011!u]%12!s/$!sz&7i2R3Hp!s3%R!sS=i2S1a!t:$S!sQ$!%rB$?!s+$!t8%2!sc+01122!sc%!&1c,=!&U3$!$sB:wO4Q7B!&e&$7q!$sJ97q!%%Pf|!{x%r!{x$r!{x+!$Z;ff|O4S7sO!$Z8>7s!#bB1!$rwDQ!#`[74c!#_6-4bO!#^>+7t!#dd\fzO4S7u!#Q]$v!vC$v!uE?u!#gm57w!#_f$7xO3S7y!u37f!u30e!u3/!$+`%7{!#`K$7|O!%SDD9!u=7O1S7}!u8$}!#gv$7~O4S80Q7x!#a&&7yQ7|!#=?%7tQ!u/$!#=?57GQ!#UhPf!t8$1O3O2S8!wE=!sH$1S83!#Ue?f~!uB$84f\!#J1C7!&/R,7wO3S85O!#PF0!s<%6Q7}O2O2S87eQ87!#;p&7t!#JM&!wE$!s<'z!#JM'!#@c+!vf$!vJ7fQ!#F&&84fK!#F&O80!#F&380!#F&6!wo<kQ7lf0Q82Q83f8!tKG!v?%CQ86!#>t+!#>i$4!#8A/8!#qU&7w!#344!}x&S88!#7j-88O3O2e!#61-i2T1o!%0X$T01021!#6+$f0fWO!$0d$?!s+$TQ4T!s_%<!s+$:!#;bc!#@,,!s+$O!t+-!#;b^!%VA$!%6qPf!{7%9Q1XQ89!#?|03}Q47!vk%:!vk0:!#;W346!#;W,48!#?;1!%=_$;!#?;s!s~&!vWd!&$+$!vW-!&,F'3DQ!&$P%8;!uy0;!uy43L!uy-3N!uy28!s+$9!uyd?!yR88!uy<1!uyJ!&Ul$!yRQ!%%7$8<!yR$<!yR12CQ2O!vW%=!vW0=!vW42!vW/2P!vW2Oi2U3Hd!#Dh$U!#@j&1!#AO3Q1vf5O6Q1tf6O6Q1r!&pO$!&tI%i2V2Hr!s}$Vi2W2Hd!s2$W!w\%!s+$V!s+$Wi2X5Epath!s5$Xi2Y5Esel!#CY$Yi2Z3Hz!#;g$Zi2[3Hs!s3%[i2\3Hz!uJ%\i2]3Hs!s3%]i2^2g!sL%^i2_2g!s>%_o").
Qed.

(** 1.4: the string at 0x10427 is "1.4" ([GzDeflCalls.zlib_version14]). *)
Lemma pl_zver_cstr : forall m, mem_inv usegs m -> cstr usegs m A_ZVERSION_GZ zlib_version14.
Proof.
  intros m Hmi. split.
  - unfold A_ZVERSION_GZ. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold zlib_version14. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

Lemma pl_oom_ro : ro_bytes usegs A_MSG_OOM (gz_bytes (msg_out_of_memory ++ [0])).
Proof. unfold A_MSG_OOM. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma pl_oom_cstr : forall m, mem_inv usegs m -> cstr usegs m A_MSG_OOM msg_out_of_memory.
Proof.
  intros m Hmi. split.
  - unfold A_MSG_OOM. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_out_of_memory. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

(** What gz_error(state, Z_MEM_ERROR, msg) leaves of a read handle with x.have = 0. *)
Lemma pl_er_err : forall (g0 : G) have' err' msg', gz_er (Some g0) -> g_mode g0 = GZ_READ -> err' = Z_MEM_ERROR ->
  have' = 0 -> msg_ok (set_msg msg' (set_err err' (set_have have' g0))) ->
  gz_er (Some (set_msg msg' (set_err err' (set_have have' g0)))).
Proof.
  intros g0 h e ms H Hm -> -> Hmo g1 E _. injection E as <-.
  destruct (H g0 eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15
                                 & H16).
  (* (R) slot 16: gz_error keeps [again] *)
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj _ (conj H10 (conj H11
         (conj Hmo (conj H13 (conj H14 (conj _ H16))))))))))))))).
  - intros Hc. exfalso. apply Hc. reflexivity.
  - right; left; reflexivity.
  - intros Hc. exfalso. cbn in Hc. unfold Z_MEM_ERROR, Z_BUF_ERROR in Hc. discriminate Hc.
Qed.

Lemma pl_ok_err : forall (g0 : G) have' err' msg', gz_ok g0 -> have' = 0 -> err' = Z_MEM_ERROR ->
  gz_ok (set_msg msg' (set_err err' (set_have have' g0))).
Proof.
  intros g0 h e ms (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                    H19 & H20 & H21 & H22 & H23 & H24 & H25) -> ->.
  refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj _ (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 H25)))))))))))))))))))))))); cbn; try unfold in_int; try unfold Z_MEM_ERROR; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The paths, for one call of gz_look                                        *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : env c sE mE (own (Some g)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_look.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x3fae0 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HgfE : gzh sE mE A (Some g).
Hypothesis Hmode : g_mode g = GZ_READ.
Hypothesis Her : gz_er (Some g).
Hypothesis Hrok : rd_ok rd_eof (Some g) sE.
Hypothesis Hhave : x_have (g_x g) = 0.

Local Notation Q := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo [] []
                       (fun r : G * Z => own (Some (fst r))) (rpos g A)).

Lemma pl_laws : env_laws usegs addr env frame client.
Proof. exact LAWS. Qed.

(** gz_state is 16-aligned (zlib 1.4: inflateInit2's S form needs the stream 8-aligned). *)
Lemma pl_A16 : A mod 16 = 0.
Proof. pose proof (Halign _ _ _ _ _ _ _ HenvE) as H. exact (Forall_inv H). Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof pl_laws as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma pl_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pl_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof.
  rewrite pl_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
  replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

Lemma pl_hA : 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63.
Proof. pose proof HgfE as H0. destruct H0 as [_ Hok]. destruct (Hok g eq_refl) as [_ H]. exact H. Qed.

(** The gz_error(state, Z_MEM_ERROR, "out of memory") call of the failure arms, and gz_look's -1. *)
Lemma pl_err_call : forall (g0 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g0)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g0 ->
  g_self g0 = g_self g -> gz_ok g0 -> g_mode g0 = GZ_READ -> gz_er (Some g0) -> x_have (g_x g0) = 0 ->
  g_size g0 = 0 -> rd_ok rd_eof (Some g0) s -> same_pos g g0 -> frm0 fc ->
  implM usegs (gz_error gops g0 Z_MEM_ERROR (Some msg_out_of_memory)) s (fun g' s' ms' => evt usegs (Q (g', -1) s') ms')
    (MS (mkR (wz PC_GLK_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz A) (wz (-4)) (wz A_MSG_OOM) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom usegs)).
Proof.
  intros g0 s m F fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hrel Hself Hok0 Hm0 Her0 Hhv0 Hsz0 Hrok0 Hpos0 Hfc.
  laws. destruct pl_hA as [HA0 HA63].
  assert (EA : addr (g_self g0) = A) by (rewrite Hself; reflexivity).
  destruct (Her0 g0 eq_refl Hm0) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok0 & _).
  pose proof (Hz0 Hsz0) as Ezn.
  pose proof Hok0 as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eain in Hzs. unfold gz_zstate in Hz. rewrite Ezn in Hz. destruct Hz as [jz Hz].
  pose proof Hmem as (_ & _ & _ & Hpm & Hmsgm).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof (Lperm _ _ _ _ _ _ _ _ (pl_perm_allocs g0 Hsz0 Ezn) Henv) as Henv'.
  (* the path block lies outside the state block, a message is a block in range *)
  assert (HOr : Forall (fun iv => addr (g_self g0) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g0))
                       (fp_of addr [(fst (g_path g0), zlen (snd (g_path g0)) + 1)])).
  { pose proof Hdisj as D. rewrite (pl_fp_nobuf g0 Hsz0 Ezn) in D. cbn [ivs_disjoint] in D. destruct D as [DA _].
    inversion DA as [|? ? Hp _]; subst. cbv beta in Hp. cbn [fst snd] in Hp.
    cbn [fp_of map fst snd]. apply Forall_cons; [cbv beta; cbn [fst snd]; lia| apply Forall_nil]. }
  assert (Hmr : forall p bs, g_msg g0 = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite (pl_fp_nobuf g0 Hsz0 Ezn) in R. unfold msg_allocs in R.
    rewrite E in R. cbn [fp_of map fst snd] in R.
    inversion R as [|? ? _ R1]; subst. inversion R1 as [|? ? _ R2]; subst. inversion R2 as [|? ? Hm _]; subst.
    cbv beta in Hm. cbn [fst snd] in Hm. unfold zlen in Hm. lia. }
  pose proof (ERR g0 Z_MEM_ERROR (Some msg_out_of_memory) A_MSG_OOM [(fst (g_path g0), zlen (snd (g_path g0)) + 1)]
                nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_MEM_ERROR; lia) Ok18
                ltac:(rewrite EA; exact HA0) ltac:(rewrite EA; exact HA63) Ok25 (or_introl eq_refl) HOr Hmok0 Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract in EC.
  eapply implM_mono.
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
    eapply EC; [exact Henv'| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta iota. rewrite EA.
    split; [exact Hhead|]. split; [exact (conj (proj1 Hpm) Ok24)|]. split; [reflexivity|].
    split; [rewrite pa_gzw_wz; reflexivity|].
    split; [exact (pl_oom_cstr m MI)|]. split; [exact pl_oom_ro|]. split; [vm_compute; discriminate|].
    split; [reflexivity| intros E; exfalso; exact (E eq_refl)]. }
  intros g' s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & GH2 & Hmsg2).
  cbv beta.
  rewrite ret_pc_even by (unfold PC_GLK_ERR; lia).
  assert (FRE : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x <
                  bv_unsigned sp + -32 + Z.of_nat (cells_size [CB 8 j; C8 s1; C8 s0; C8 ra]) -> m2 x = m x).
  { intros x Hx. eapply Labove; [exact Hfr2| rewrite pl_sp'; lia| exact I]. }
  pose proof (pa_rw_cells_eq usegs m m2 _ _ FR FRE) as FR2.
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pl_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  eapply evt_mono.
  { eapply glk_after_error with (A := A) (lo := lo) (j := j); first [exact FR2 | exact STK2 | exact MI2 | lia]. }
  intros ms3 H3. unfold glk_ret in H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU30 & WM3 & MI3 & STK3 & _).
  assert (MU3 : munch [(lo, bv_unsigned sp)] m2 m3) by (eapply munch_weaken; [|exact MU30]; intros x _; exact I).
  destruct Herr' as (have' & err' & msg' & Eg' & Eerr' & Ehave'). subst g'.
  assert (Eh : have' = 0) by (destruct Ehave' as [Eh| Eh]; [exact Eh| rewrite Eh; exact Hhv0]).
  assert (Ee : err' = Z_MEM_ERROR) by (destruct Eerr' as [Ee| Ee]; exact Ee).
  subst have' err'.
  assert (Hsz2 : g_size (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0))) = 0) by exact Hsz0.
  assert (Ezn2 : s_z (g_strm (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0)))) = ZNone) by exact Ezn.
  assert (Eain2 : s_ain (g_strm (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0)))) = 0) by exact Eain.
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  (* env: the frame pops, then nothing written outside the free stack *)
  pose proof (pl_frame_stk m2 lo (bv_unsigned sp) j s1 s0 ra STK2 FR2 ltac:(lia)) as STKt.
  pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv2 HenvE ltac:(rewrite pl_sp'; lia)
                ltac:(rewrite pl_sp'; exact STKt)) as Henv4.
  pose proof (Lperm _ _ _ _ _ _ _ _ (Permutation_sym (pl_perm_allocs _ Hsz2 Ezn2)) Henv4) as Henv5.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some (set_msg msg' (set_err Z_MEM_ERROR
                   (set_have 0 g0)))))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s' m2 m3 _ sp tp lo Henv5 MU3' WM3 MI3) as [Henv6 Hfr6].
  split; [exact Henv6|].
  pose proof (Lmono c s s' m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia) (fun x H => H))
    as Fr2.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) Hfr6)|].
  split; [apply keeps_nil|].
  (* the result: -1, the handle as gz_error left it *)
  rewrite EA in Hk2, GH2.
  destruct (pl_fp_msg g0 (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0))) Hsz0 Ezn Hsz2 Ezn2 eq_refl eq_refl
              Hdisj Hrng (fun p bs E => proj2 (Hmsg2 p bs E))) as [Hdisj2 Hrng2].
  unfold rd_pos. split; [|split].
  2: { cbn [fst]. destruct Hpos0 as (P1 & P2 & P3 & _ & P5). refine (conj P1 (conj P2 (conj P3 (conj _ P5)))).
       rewrite Hhave. reflexivity. }
  2: { unfold look_res. cbn [fst snd]. split; [intros E; discriminate E|].
       intros _. split; intros Hc; cbn in Hc; discriminate Hc. }
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [right; reflexivity|]. split; [exact Hm0|].
  split; [|split; [exact (pl_er_err g0 0 Z_MEM_ERROR msg' Her0 Hm0 eq_refl eq_refl Hmo')|]].
  2: { intros g1 E _. injection E as <-. eapply rd_frame; [exact Hfr2| exact (Hrok0 g0 eq_refl Hm0)]. }
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| | exact Eain| exact MU3| exact WM3|].
  2: { pose proof (law_below _ _ _ _ _ _ _ Henv5) as Hb.
       change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks (set_msg msg' (set_err Z_MEM_ERROR
                 (set_have 0 g0))))) in Hb.
       eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
       split; [lia| exact I]. }
  split; [split; [rewrite <- EA; reflexivity|]|].
  2: { intros g1 E. injection E as <-. exact (conj (pl_ok_err g0 0 Z_MEM_ERROR msg' Hok0 eq_refl eq_refl) (conj HA0 HA63)). }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact GH2|].
  split.
  { rewrite Eain2. eapply pa_keeps_cells; [exact Hzs| exact Hk2| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. lia. }
  split.
  { destruct Hfields as (F1 & F2' & F3 & F4 & F5 & F6 & F7 & F8).
    refine (conj F1 (conj F2' (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
    intros [Hs _]. exfalso. apply Hs. exact Hsz0. }
  split.
  { split; [intros Hs; exfalso; apply Hs; exact Hsz0|].
    split; [intros [Hs _]; exfalso; apply Hs; exact Hsz0|].
    split; [intros Ha; exfalso; apply Ha; exact Eain|].
    split.
    - change (u8arr usegs m2 (addr (fst (g_path g0))) (gz_bytes (snd (g_path g0) ++ [0]))).
      eapply u8arr_agree; [exact Hpm|].
      eapply keeps_agree_iv; [exact Hk2| right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    - intros p bs E. exact (proj1 (Hmsg2 p bs E)). }
  split.
  { unfold gz_zstate. rewrite Ezn2. exists jz.
    eapply pa_keeps_cells; [exact Hz| exact Hk2| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
    cbn [cells_size csize]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia. }
  split; [exact Hdisj2| exact Hrng2].
Qed.

Lemma pl_sub_nil : forall O, sub_fp [] (fp_of addr O).
Proof. intros O x _. exact I. Qed.

(** A write inside what the gz layer owns, between calls (gz_look's frame pushed). *)
Lemma pl_own_step : forall s m m1 O W, env c s m O (wz (bv_unsigned sp + -32)) tp lo ->
  munch W m m1 -> wmono usegs m m1 -> mem_inv usegs m1 -> sub_fp W (fp_of addr O) ->
  env c s m1 O (wz (bv_unsigned sp + -32)) tp lo /\ frame c s s m m1 sp [].
Proof.
  intros s m m1 O W Henv MU WM MI HW. laws.
  assert (MU' : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -32))) :: fp_of addr O) m m1).
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s m m1 _ _ tp lo Henv MU' WM MI) as [Henv1 Hfr1]. split; [exact Henv1|].
  exact (Lmono c s s m m1 sp (wz (bv_unsigned sp + -32)) [] [] Hfr1 ltac:(rewrite pl_sp'; lia) (fun x H => H)).
Qed.

(** The gz_avail call (at the first call site, or at the second when [two]), and gz_look's return with its result. *)
Lemma pl_avail_call : forall (two : bool) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) ->
  g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 -> same_pos g g1 ->
  frm0 fc ->
  implM usegs (gz_avail gops gfuel g1) s
    (fun z s' ms' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ evt usegs (Q z s') ms')
    (MS (mkR (wz (if two then PC_GLK_AVAIL2 else PC_GLK_AVAIL)) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A)
             (wz (A + 136)) (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom usegs)).
Proof.
  intros two g1 s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc.
  laws.
  pose proof (AVAIL g1 A Hsz1) as AV. unfold gz_contract, call_contract in AV.
  eapply implM_mono.
  { change (wz GZ_AVAIL) with (wz (gzio_pc_u FGz_avail)).
    eapply AV; [exact Henv| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta. unfold rd_live. exact (conj (conj Hgf eq_refl) (conj Hm1 (conj Her1 Hrok1))). }
  intros [ga ra'] s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres). destruct Hres as [Hres [Hposa Hlra]].
  destruct Hres as (Ec0 & Hr & Hmga & Hgfa & Hera & Hroka). cbn [fst snd] in Ec0, Hr, Hmga, Hgfa, Hera, Hroka.
  destruct (Hera ga eq_refl Hmga) as (_ & _ & Eaina & _).
  split; [exact Hr|]. split; [exact Eaina|].
  rewrite ret_pc_even by (destruct two; unfold PC_GLK_AVAIL, PC_GLK_AVAIL2; lia). subst c0. rewrite pa_gzw_wz.
  (* what the caller knew, across gz_avail *)
  assert (FRE : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x <
                  bv_unsigned sp + -32 + Z.of_nat (cells_size [CB 8 j; C8 s1; C8 s0; C8 ra]) -> m2 x = m x).
  { intros x Hx. eapply Labove; [exact Hfr2| rewrite pl_sp'; lia| exact I]. }
  pose proof (pa_rw_cells_eq usegs m m2 _ _ FR FRE) as FR2.
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pl_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  pose proof Hgfa as Hgfa0. destruct Hgfa as [[Hfa Hrela] Hoka].
  destruct Hrela as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & p1 & p2 &
                     Hh & Hzs & _).
  rewrite Eaina in Hzs.
  eapply evt_mono.
  { destruct two;
      [ eapply glk_after_avail2 with (A := A) (lo := lo) (r := ra') (ni := ni) (ti := ti) (no := no) (ao := ao)
          (to := to) (zp1 := p1) (zp2 := p2) (j := j)
      | eapply glk_after_avail with (A := A) (lo := lo) (r := ra') (ni := ni) (ti := ti) (no := no) (ao := ao)
          (to := to) (zp1 := p1) (zp2 := p2) (j := j)];
      first [exact FR2 | exact STK2 | exact Hzs | exact MI2 | exact Hr | lia]. }
  intros ms3 H3. unfold glk_ret in H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU30 & WM3 & MI3 & STK3 & _).
  assert (MU3 : munch [(lo, bv_unsigned sp)] m2 m3) by (eapply munch_weaken; [|exact MU30]; intros x _; exact I).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  (* env: the frame pops, then nothing written outside the free stack *)
  pose proof (pl_frame_stk m2 lo (bv_unsigned sp) j s1 s0 ra STK2 FR2 ltac:(lia)) as STKt.
  pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv2 HenvE ltac:(rewrite pl_sp'; lia)
                ltac:(rewrite pl_sp'; exact STKt)) as Henv4.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some ga))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s' m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
  split; [exact Henv5|].
  pose proof (Lmono c s s' m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia) (fun x H => H))
    as Fr2.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) Hfr5)|].
  split; [apply keeps_nil|].
  unfold rd_pos. split; [|split; [cbn [fst] in Hposa |- *; exact (same_pos_trans g g1 ga Hpos1 Hposa)| exact Hlra]].
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [exact Hr|]. split; [exact Hmga|].
  split; [|split; [exact Hera| exact Hroka]].
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgfa0| exact Eaina| exact MU3| exact WM3|].
  pose proof (law_below _ _ _ _ _ _ _ Henv2) as Hb.
  change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks ga)) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(** gz_look's return with [r] from inside its frame at [m]: the frame popped, the writes since [m] the handle's own. *)
Lemma pl_ret : forall (g2 g' : G) (s : St) (m m3 : mem) (j : list byte) (W : list (Z * Z)) (r : Z)
    (w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 : word) (F : bvmap 5 word) (fc : bv 32),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g2)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  munch W m m3 -> wmono usegs m m3 -> mem_inv usegs m3 -> sub_fp W (fp_of addr (own (Some g2))) ->
  own (Some g') = own (Some g2) ->
  rpos g A (g', r) s m3 (wz r) ->
  frm0 fc ->
  Q (g', r) s (MS (mkR ra sp gp tp w0 w1 w2 s0 s1 (wz r) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6)
                  F (ret_pc ra) fc None m3 (seg_rom usegs)).
Proof.
  intros g2 g' s m m3 j W r w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F fc FR Henv Hfr MU WM MI HW Eown Hpos Hfc.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (pl_frame_stk m lo (bv_unsigned sp) j s1 s0 ra STK FR ltac:(lia)) as STKt.
  pose proof (Lpop c s m _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv HenvE ltac:(rewrite pl_sp'; lia)
                ltac:(rewrite pl_sp'; exact STKt)) as Henv4.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g2))) m m3).
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s m m3 _ sp tp lo Henv4 MU' WM MI) as [Henv5 Hfr5].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eown; exact Henv5|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr5)|].
  split; [apply keeps_nil| exact Hpos].
Qed.

(** The 'G' arm (direct = -1, junk = -1), from inflateReset's call: the stream reset, then direct = 0, junk = 0,
    how = GZIP and gz_look's 0. *)
Lemma pl_reset_call : forall (g1 : G) (i : IS) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) ->
  g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> same_pos g g1 -> g_size g1 <> 0 ->
  g_direct g1 = -1 -> g_junk g1 = -1 -> s_z (g_strm g1) = ZInf i -> frm0 fc ->
  evt usegs (Q (reset_of g1 (gi_reset gops i), 0) s)
    (MS (mkR (wz PC_GLK_GRESET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz (A + 136))
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_IRESET) fc None m (seg_rom usegs)).
Proof.
  intros g1 i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm1 Her1 Hrok1 Hpos1 Hsz1 Hd1 Hj1
         Hz1 Hfc.
  laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g1 eq_refl) as [Hgok [HA0 HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain & _).
  rewrite Eain in Hzs.
  unfold gz_zstate in Hz. rewrite Hz1 in Hz. destruct Hz as (Hzri & Eti & Eto). subst ti to.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  (* inflateReset(&strm) *)
  pose (O := (g_self g1, GZ_STATE_SIZE) :: noz g1).
  assert (Eown : own (Some g1) = O ++ iblocks i).
  { cbn [owned]. unfold gz_allocs, gz_owned, z_allocs, O, noz, msg_allocs. rewrite Hz1.
    replace (g_size g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz1).
    cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity. }
  destruct (noz_sep addr dblocks iblocks g1 Hsz1 Hdisj) as [Hnz Hzs_self].
  unfold z_allocs in Hnz, Hzs_self. rewrite Hz1 in Hnz, Hzs_self. rewrite <- Hfile in Hnz, Hzs_self.
  set (Kx := (A, A + GZ_OFF_STRM) :: fp_of addr (noz g1)).
  assert (Hdk : disj_all ((A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx).
  { unfold disj_all, Kx. constructor.
    - cbn [disjoint_from fst snd]. split; [unfold GZ_OFF_STRM; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
      unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. lia.
    - eapply Forall_impl; [|exact Hnz]. intros [x y] [H1 H2]. cbn [fst snd disjoint_from] in H1, H2 |- *.
      split; [unfold GZ_STATE_SIZE, ZSTREAM_SIZE, GZ_OFF_STRM in *; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact H2]. intros [x' y'] H. cbn [fst snd] in H |- *. lia. }
  assert (Hoi : owned_in addr (O ++ iblocks i) [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { constructor; [|constructor]. exists A, (A + GZ_STATE_SIZE).
    split; [| cbn [fst snd]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE, GZ_OFF_STRM; lia].
    unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity. }
  assert (Hkx : kx_off addr (O ++ iblocks i) (wz (bv_unsigned sp + -32)) Kx).
  { apply kit_kx_owned. unfold Kx. constructor.
    - exists A, (A + GZ_STATE_SIZE). split; [| cbn [fst snd]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
      unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity.
    - apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
      unfold O. cbn [app]. right. unfold fp_of in Hiv |- *. rewrite map_app. apply in_or_app. left. destruct iv; exact Hiv. }
  (* ireset_spec_u's three 1.4 UBSan premises *)
  assert (Hal8 : (A + GZ_OFF_STRM) mod 8 = 0) by (pose proof pl_A16; unfold GZ_OFF_STRM; lia).
  assert (Hsep3 : Forall (fun iv => A + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= A + GZ_OFF_STRM)
                    (fp_of addr (iblocks i))).
  { eapply Forall_impl; [|exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
    unfold GZ_STATE_SIZE, ZSTREAM_SIZE, GZ_OFF_STRM in *. lia. }
  assert (Hpos3 : Forall (fun iv => 0 < fst iv) (fp_of addr (iblocks i))).
  { assert (Hr : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (O ++ iblocks i))).
    { rewrite <- Eown. exact Hrng. }
    unfold fp_of in Hr. rewrite map_app in Hr. apply Forall_app in Hr. destruct Hr as [_ Hr].
    eapply Forall_impl; [|exact Hr]. intros iv [H _]. exact H. }
  pose proof (IRESET O (A + GZ_OFF_STRM) ni 0 no ao i p1 p2 Kx Hdk Hoi ltac:(unfold GZ_OFF_STRM; lia) Hal8 Hsep3 Hpos3)
    as IC.
  unfold call_contract in IC.
  eapply evt_cut.
  { apply (pl_call_ret (gi_reset gops i)).
    change (wz GLK_IRESET) with (wz GZC_INFLATERESET_U).
    eapply IC; [rewrite <- Eown; exact Henv| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta. split; [exact Hzs|]. split; [exact Hzri|]. split; [unfold GZ_OFF_STRM; reflexivity| exact Hkx]. }
  intros ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as (Ec0 & Hib & [p1' [p2' Hzs2]] & Hzri2).
  rewrite ret_pc_even by (unfold PC_GLK_GRESET; lia).
  cbv beta in Henv2. rewrite <- Eown in Henv2.
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr2| rewrite pl_sp'; lia| exact I]. }
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pl_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (GH2 : rw_cells usegs m2 A
             (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1)))
                (g_size g1) (g_want g1) inp outp (g_direct g1) how start eof past (g_level g1) (g_strategy g1) rst skip
                (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 pad0) pad1)).
  { eapply pa_keeps_cells; [exact Hhead| exact Hk2| left; reflexivity| lia|].
    rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  pose proof (glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 GH2) as GG2.
  rewrite Hd1, Hj1 in GG2.
  (* direct = 0, junk = 0, how = GZIP; the return *)
  eapply evt_mono.
  { eapply glk_after_reset with (A := A) (lo := lo) (j := j);
      first [exact FR2 | exact STK2 | exact GG2 | exact MI2 | lia]. }
  intros ms3 Hret. unfold glk_ret in Hret.
  destruct Hret as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                    -> & MU3 & WM3 & MI3 & _ & GH3).
  cbn [Z.eqb Pos.eqb] in GH3.
  set (g' := reset_of g1 (gi_reset gops i)).
  eapply pl_ret with (g2 := g1) (W := [(A, A + GZ_OFF_STRM)]);
    [exact FR2| exact Henv2| | exact MU3| exact WM3| exact MI3| | exact (own_reset dblocks iblocks g1 i _ Hz1 Hib)| |
     exact Hfc2].
  { pose proof (Lmono c s s m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia) (fun x H => H))
      as Fr2.
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2). }
  { intros x Hx. cbn [outside]. split; [|exact I].
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g1)) as H. rewrite <- Hfile in H.
    unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia. }
  unfold rd_pos, rd_res, rd_after. cbn [fst snd].
  split; [|split].
  2: { exact Hpos1. }
  2: { unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz1| intros E; discriminate E]. }
  split; [rewrite pa_gzw_wz; reflexivity|].
  split; [left; reflexivity|]. split; [exact Hm1|].
  split; [|split].
  2: { exact (er_reset g1 (gi_reset gops i) Her1 Hm1 Hsz1 Hj1). }
  2: { intros g0 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok1 g1 eq_refl Hm1)). }
  split; [split; [exact Hfile|]|].
  2: { intros g0 E. injection E as <-. exact (conj (ok_reset g1 (gi_reset gops i) Hgok Hm1) (conj HA0 HA63)). }
  rewrite Hfile.
  assert (Hmem2 : gz_mem usegs addr dblocks iblocks m2 g1 inp outp ni).
  { eapply gz_mem_keeps_noz; [exact Hfields| exact Hmem| exact Hsz1| | exact Hk2|].
    - intros Ha. exfalso. exact (Ha Eain).
    - intros iv Hiv. unfold Kx. right. exact Hiv. }
  eapply (rel_hd addr dblocks iblocks zrd zri d_tin d_tout i_tin i_tout zrd_frame zri_frame m2 m3 g1 g' nxt inp outp
            start skip ni no (i_tin (gi_reset gops i)) (i_tout (gi_reset gops i)) GZIP eof past rst ao pad0 pad1 p1' p2');
    [exact Hfields| exact Hmem2| | exact Hdisj| exact Hrng| | exact WM3| | | | | reflexivity| reflexivity| reflexivity
    | reflexivity| reflexivity| | reflexivity| exact Hm1| exact Hm1].
  - unfold gz_zstate, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z].
    rewrite <- Hfile. exact (conj Hzri2 (conj eq_refl eq_refl)).
  - eapply munch_weaken; [|exact MU3]. intros x Hx. unfold hz_iv in Hx. rewrite <- Hfile in Hx.
    cbn [outside] in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I].
  - rewrite <- Hfile. apply (glk_hd_to g'); [exact Hm1| exact L16|].
    replace (g_junk g') with 0 by (unfold g', reset_of; cbn [set_direct set_junk g_junk]; rewrite Hj1; reflexivity).
    exact GH3.
  - rewrite <- Hfile. change (s_ain (g_strm g')) with (s_ain (g_strm g1)). rewrite Eain.
    eapply rw_cells_transport; [exact Hzs2| exact MU3| exact WM3|].
    rewrite zs_head_size. cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
  - exact (fields_reset addr g1 (gi_reset gops i) inp outp nxt start skip ni no how eof past rst ao Hfields Hm1).
  - right. split; reflexivity.
  - unfold z_allocs, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z]. rewrite Hz1. exact Hib.
Qed.

(** At the direct / junk test (frame pushed, the buffers and the inflate state allocated): the three arms. *)
Lemma pl_tst : forall (g1 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) ->
  g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 -> same_pos g g1 ->
  frm0 fc ->
  implM usegs (gz_look gops gfuel g1) s Q
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom usegs)).
Proof.
  intros g1 s m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc.
  laws.
  destruct (Her1 g1 eq_refl Hm1) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok &
                                     Hob & Hjk & Hbuf).
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eain in Hzs.
  pose proof (glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hhead) as GH.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  assert (Hdi : - 2 ^ 31 <= g_direct g1 < 2 ^ 31) by (destruct Edir as [E|[E|E]]; rewrite E; lia).
  assert (Hfar : Forall (fun iv => disjoint_from [] (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g1))
    by (apply Forall_forall; intros iv _; exact I).
  destruct Hjk as [Ej|Ej].
  - destruct (Z.eq_dec (g_direct g1) (-1)) as [Ed|Ed].
    + (* a 'G' handle's first look: inflateReset *)
      destruct (Hz1 Hsz1) as [i Ei].
      apply (pl_model_reset g1 i s Q _ Hsz1 Ed Ej Ei).
      rewrite Ed, Ej in GH.
      eapply evt_cut.
      { eapply glk_tst_reset with (A := A) (lo := lo) (j := j);
          first [exact FR | exact STK | exact GH | exact MI | lia]. }
      intros ms1 Hat. unfold glk_at in Hat.
      destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                       -> & Ha0 & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
      subst b0.
      destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
      eapply pl_reset_call; [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hm1| exact Her1|
                             exact Hrok1| exact Hpos1| exact Hsz1| exact Ed| exact Ej| exact Ei| exact Hfc].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact Hfar].
    + (* auto-detect at the start: gz_avail *)
      apply (pl_model_avail g1 s Q _ Hsz1 Ed ltac:(lia)).
      eapply implM_evt.
      { eapply glk_tst_avail with (A := A) (lo := lo) (j := j);
          first [exact FR | exact STK | exact GH | exact MI | exact Ed | lia]. }
      intros ms1 Hat. unfold glk_at in Hat.
      destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                       -> & Ha0 & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
      subst b0.
      destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
      eapply (pl_avail_call false); [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hm1|
                                     exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact Hfar].
  - (* a later member: wait for input with gz_avail, the second site *)
    apply (pl_model_avail2 g1 s Q _ Hsz1 Ej Eain).
    rewrite Ej in GH.
    eapply implM_evt.
    { eapply glk_tst_avail2 with (A := A) (lo := lo) (j := j) (ni := ni) (ti := ti) (no := no) (ao := ao) (to := to)
        (zp1 := p1) (zp2 := p2);
        first [exact FR | exact STK | exact GH | exact Hzs | exact MI | lia]. }
    intros ms1 Hat. unfold glk_at in Hat.
    destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                     -> & Ha0 & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
    subst b0.
    destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
    eapply (pl_avail_call true); [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hm1|
                                  exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc].
    eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact Hfar].
Qed.

(** size <> 0: the frame, then the test. *)
Lemma pl_nz : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  g_size g <> 0 -> frm0 fc ->
  implM usegs (gz_look gops gfuel g) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None mE (seg_rom usegs)).
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hnz Hfc. laws.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof HgfE as Hgf0. pose proof HgfE as Hgf1. destruct Hgf1 as [[_ Hrel] Hok].
  destruct (Hok g eq_refl) as [Hgok [Hnz0 Hhi]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode Hhead) as GH.
  assert (Hsz30 : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; [contradiction| lia]).
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  eapply implM_evt.
  { eapply glk_nz_to_tst with (A := A) (lo := lo); first [exact pl_A16 | exact GH | exact STK | exact MI | lia]. }
  intros ms1 Hat. unfold glk_tst in Hat.
  destruct Hat as (ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & [j FR] & STK1 & GH1 & MU1 & WM1 & MI1).
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -32)) tp lo HenvE ltac:(rewrite pl_sp'; lia) MU1' WM1 MI1)
    as Henv1.
  pose proof (Lloc c sE mE m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
  eapply pl_tst; [exact FR| exact Henv1| exact Fr1| | exact Hmode| exact Her| exact Hrok| exact Hnz|
                  exact (same_pos_refl g)| exact Hfc].
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1|].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(* ------------------------------------------------------------------------- *)
(* size = 0: what the handle is at the entry                                 *)
(* ------------------------------------------------------------------------- *)

Variables (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 jz : list byte).
Local Notation hd size inp' outp' :=
  (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
           (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
           (pad0_14 g pad0) pad1).
Hypothesis Hhead : rw_cells usegs mE A (hd (g_size g) inp outp).
Hypothesis Hzs : rw_cells usegs mE (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2).
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao.
Hypothesis Hpath : u8arr usegs mE (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Hypothesis Hmsg : forall p bs, g_msg g = Some (p, bs) -> u8arr usegs mE (addr p) (gz_bytes (bs ++ [0])).
Hypothesis Hzz : rw_cells usegs mE (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz].
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).
Hypothesis Hsz0 : g_size g = 0.

(** The head as [RLook]'s segments take it ([RLook.glk_hd]: junk and again as word cells), and back. *)
Local Notation ghd size inp' outp' :=
  (glk_hd (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
          (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip (g_err g)
          (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1).

Lemma pl_pad0_len : (16 <= length pad0)%nat.
Proof. eapply head_cells_pad0_len. exact Hhead. Qed.

Lemma pl_hd_of : forall m size inp' outp', rw_cells usegs m A (hd size inp' outp') -> rw_cells usegs m A (ghd size inp' outp').
Proof. intros m size inp' outp' H. exact (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode H). Qed.

Lemma pl_hd_to : forall m size inp' outp', rw_cells usegs m A (ghd size inp' outp') -> rw_cells usegs m A (hd size inp' outp').
Proof. intros m size inp' outp' H. exact (glk_hd_to g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode pl_pad0_len H). Qed.

Lemma pl_er_parts : g_how g = LOOK /\ s_ain (g_strm g) = 0 /\ 0 < g_want g < 2 ^ 30 /\ 0 <= g_fd g
                    /\ s_z (g_strm g) = ZNone.
Proof.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  destruct Ehow as [Ehow|(_ & _ & Hc)]; [|exfalso; exact (Hc Hsz0)].
  exact (conj Ehow (conj Eain (conj Hwant (conj Hfd (Hz0 Hsz0))))).
Qed.

Lemma pl_gok : gz_ok g.
Proof. pose proof HgfE as H0. destruct H0 as [_ Hok]. exact (proj1 (Hok g eq_refl)). Qed.

Lemma pl_fp_split : gz_fp addr dblocks iblocks g = (A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g).
Proof. reflexivity. Qed.

(** What the handle owns besides its block lies below the stack and outside the block. *)
Lemma pl_owned_out : Forall (fun iv => snd iv <= lo /\ (A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A))
                            (fp_of addr (gz_owned dblocks iblocks g)).
Proof.
  pose proof Hdisj as H. rewrite pl_fp_split in H. cbn [ivs_disjoint fst snd] in H. destruct H as [H _].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (Forall (fun iv => snd iv <= lo) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in Hb.
  inversion Hb as [|? ? _ Hb']; subst. rewrite Forall_forall in H, Hb' |- *. intros iv Hiv.
  pose proof (H iv Hiv). pose proof (Hb' iv Hiv). cbv beta in *. lia.
Qed.

(** The path and the message, unchanged. *)
Definition pl_pm (m : mem) : Prop :=
  u8arr usegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr usegs m (addr p) (gz_bytes (bs ++ [0]))).

Lemma pl_pm_keeps : forall m m' K, pl_pm m -> keeps usegs K m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv K) -> pl_pm m'.
Proof.
  intros m m' K [Hp Hm] HK HKi.
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
                n = Z.of_nat (length bs) -> u8arr usegs m (addr p) (gz_bytes bs) -> u8arr usegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En Hu. eapply u8arr_agree; [exact Hu|].
    eapply keeps_agree_iv; [exact HK| apply HKi; exact Hin| lia|]. unfold gz_bytes. rewrite length_map. lia. }
  split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hp].
    apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs E. apply (T p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| exact (Hm p bs E)].
    apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
Qed.

Lemma pl_pm_munch : forall m m' W, pl_pm m -> munch W m m' -> wmono usegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) -> pl_pm m'.
Proof.
  intros m m' W [Hp Hm] Hmu Hwm HW. rewrite Forall_forall in HW.
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
                n = Z.of_nat (length bs) -> u8arr usegs m (addr p) (gz_bytes bs) -> u8arr usegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En [Hb Hw]. pose proof (HW _ Hin) as D. cbn [fst snd] in D. split.
    - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
      replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
    - eapply wr_at_transport; [exact Hw| exact Hwm]. }
  split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hp].
    apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs E. apply (T p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| exact (Hm p bs E)].
    apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
Qed.

(** The allocations along the way: the entry's, then [in], then [out]. *)
Definition pl_O1 (rin : option ptr) : list (ptr * Z) :=
  match rin with Some p => (p, g_want g) :: own (Some g) | None => own (Some g) end.
Definition pl_O2 (rin rout : option ptr) : list (ptr * Z) :=
  match rout with Some p => (p, g_want g * 2) :: pl_O1 rin | None => pl_O1 rin end.

Lemma pl_sub_O1 : forall rin iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr (pl_O1 rin)).
Proof. intros rin iv H. destruct rin as [pi|]; unfold pl_O1; [right; exact H| exact H]. Qed.

Lemma pl_sub_O2 : forall rin rout iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr (pl_O2 rin rout)).
Proof.
  intros rin rout iv H. destruct rout as [po|]; unfold pl_O2; [right|]; apply pl_sub_O1; exact H.
Qed.

Lemma pl_sub_sb : forall O k, In (A, A + GZ_STATE_SIZE) (fp_of addr O) -> 0 <= k <= GZ_STATE_SIZE ->
  sub_fp [(A, A + k)] (fp_of addr O).
Proof.
  intros O k Hin Hk x Hx. cbn [outside]. split; [|exact I]. pose proof (outside_in _ _ _ _ Hx Hin). lia.
Qed.

(** After a callee returns to gz_look: its frame, the stack, cells in the state block and the path / message. *)
Lemma pl_after_call : forall s s' m m' O' K j,
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  frame c s s' m m' (wz (bv_unsigned sp + -32)) [] -> keeps usegs K m m' ->
  (forall iv, In iv (gz_fp addr dblocks iblocks g) -> In iv K) ->
  env c s' m' O' (wz (bv_unsigned sp + -32)) tp lo ->
  rw_cells usegs m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]
  /\ stk usegs m' lo (bv_unsigned sp + -32) /\ mem_inv usegs m'
  /\ (forall a cs, rw_cells usegs m a cs -> A <= a -> a + Z.of_nat (cells_size cs) <= A + GZ_STATE_SIZE ->
        rw_cells usegs m' a cs)
  /\ (pl_pm m -> pl_pm m').
Proof.
  intros s s' m m' O' K j FR Hfr HK HKi Henv. laws.
  split.
  { eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr| rewrite pl_sp'; lia| exact I]. }
  split.
  { pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pl_sp' in S.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in S by lia. exact S. }
  split; [exact (Lmi _ _ _ _ _ _ _ Henv)|].
  split.
  - intros a cs Hc H1 H2. eapply pa_keeps_cells; [exact Hc| exact HK| apply HKi; apply in_gzfp_self| exact H1| exact H2].
  - intros Hp. eapply pl_pm_keeps; [exact Hp| exact HK|]. intros iv Hiv. apply HKi. apply in_gzfp_owned. exact Hiv.
Qed.

(** At gz_error's entry on a failure arm: the handle at [A] is [g] (no buffers), its head as the arm left it. *)
Lemma pl_rel_nobuf : forall m pin pout ni' j',
  rw_cells usegs m A (hd 0 pin pout) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni' 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] ->
  pl_pm m ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g.
Proof.
  intros m pin pout ni' j' GH ZS ZZ [Hp Hm].
  destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn).
  exists nxt, pin, pout, start, skip, ni', no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [rewrite Hsz0; exact GH|].
  split; [rewrite Eain; exact ZS|].
  split.
  { pose proof (pl_fields_nobuf g inp outp pin pout nxt start skip ni no how eof past rst ao Hfields Hsz0 Eain) as F.
    destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))).
    - intros H. contradiction.
    - (* size 0, so only the size-0 half, which names no next_in *)
      intros Hw. split; [intros H; contradiction| exact (proj2 (F9 Hw))]. }
  split.
  { split; [intros H; contradiction|]. split; [intros [H _]; contradiction|].
    split; [intros H; contradiction|]. split; [exact Hp| exact Hm]. }
  split; [unfold gz_zstate; rewrite Ezn; exists j'; exact ZZ|].
  split; [exact Hdisj| exact Hrng].
Qed.

(** The allocation-failure arm, from free(out) on (gz_error's call: [pl_err_call]). *)
Lemma pl_af_err : forall (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (pin pout : Z),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd 0 pin pout) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> frm0 fc ->
  implM usegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s
    (fun g' s' ms' => evt usegs (Q (g', -1) s') ms')
    (MS (mkR (wz PC_GLK_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FIN) fc None m (seg_rom usegs)).
Proof.
  intros s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j pin pout FR Henv Hfr Hrd GH ZS ZZ PM Hfc. laws.
  destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_fail_to_error with (A := A) (lo := lo) (size := 0) (pin := pin) (pout := pout) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & (Ha0 & Ha1 & Ha2) & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0 b1 b2.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (ZZ1 : rw_cells usegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  destruct pl_er_parts as (_ & _ & _ & _ & _).
  eapply pl_err_call; [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)|
                       exact (pl_rel_nobuf m1 pin pout ni jz GH1 ZS1 ZZ1 PM1)| reflexivity| exact pl_gok| exact Hmode|
                       exact Her| exact Hhave| exact Hsz0| | exact (same_pos_refl g)| exact Hfc].
  intros g1 E _. injection E as <-. exact Hrd.
Qed.

(** ... from free(in) on. *)
Lemma pl_af_free_in : forall (rin : option ptr) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (pout : Z),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O1 rin) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd 0 (pl_pa rin) pout) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> frm0 fc ->
  implM usegs (gfree gops rin) s (fun _ s7 ms7 =>
      implM usegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s7
        (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7)
    (MS (mkR (wz PC_GLK_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FOUT) fc None m (seg_rom usegs)).
Proof.
  intros rin s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j pout FR Henv Hfr Hrd GH ZS ZZ PM Hfc. laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_fail_to_free_in with (A := A) (lo := lo) (size := 0) (pin := pl_pa rin) (pout := pout) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & Ha0 & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (ZZ1 : rw_cells usegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1) as Hfr01.
  assert (Kin : forall iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr ([] ++ own (Some g)))).
  { intros iv H. exact H. }
  destruct rin as [pi|]; [pose proof (FREE [] (own (Some g)) pi (g_want g)) as FC|
                          pose proof (FREE0 (own (Some g))) as FC];
    unfold call_contract in FC;
    (eapply implM_mono;
     [ change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree));
       eapply FC; [exact Henv1| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc]|]);
    intros u s7' ms7 Hpost; unfold gz_post in Hpost;
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F7 & fc7 & m7 &
                       -> & Hfc7 & Henv7 & Hfr7 & Hk7 & _);
    cbv beta; rewrite ret_pc_even by (unfold PC_GLK_FIN; lia);
    destruct (pl_after_call s s7' m1 m7 _ _ j1 FR1 Hfr7 Hk7 Kin Henv7) as (FR7 & STK7 & MI7 & Hcells & Hpm);
    (eapply pl_af_err;
     [ exact FR7| exact Henv7|
       exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr01
                (Lmono c s s7' m1 m7 sp (wz (bv_unsigned sp + -32)) [] [] Hfr7 ltac:(rewrite pl_sp'; lia) (fun x H => H)))|
       exact (rd_frame c s s7' m1 m7 _ [] (g_fd g) Hfr7 Hrd)|
       apply Hcells; [exact GH1| lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia]|
       apply Hcells; [exact ZS1| unfold GZ_OFF_STRM; lia| rewrite zs_head_size; unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia]|
       apply Hcells; [exact ZZ1| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia| cbn [cells_size csize];
                      unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia]|
       exact (Hpm PM1)| exact Hfc7]).
Qed.

(** The allocation-failure arm: in or out NULL; free(out), free(in), gz_error, -1. *)
Lemma pl_alloc_fail : forall (rin rout : option ptr) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  (rin = None \/ rout = None) ->
  (forall p, rin = Some p -> 0 < addr p < 2 ^ 63) -> (forall p, rout = Some p -> 0 < addr p < 2 ^ 63) ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 rin rout) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd 0 (pl_pa rin) outp) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> frm0 fc ->
  implM usegs (gfree gops rout) s (fun _ s6 ms6 =>
      implM usegs (gfree gops rin) s6 (fun _ s7 ms7 =>
        implM usegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s7
          (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7) ms6)
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz (pl_pa rout)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom usegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_UPLook ()) [] "#4gup%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g00CNS10p,3ptrO1Q!s1,p,2Stg00f@S11g00ebS12g00A_S13Q!s%1g00BDS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q10Q11Q12Q16!sW%<O1S1=pB1000S1>g00fcQ!t;$BiS1?!t2$!t&&@O1Q1;O2S1A!sk'8!s@%BQ1;!s%Jg00:ES1CQ!tH%Dg00GhS1Eg001>S1F!u|-fDg00_RS1G!s8'O3Q!sH1CQ!sC/O2!s2%!sK2Fg00E=S1H!s8%f0O2S1IO3g00?3S1Jg00?NS1Kg003DS1Lp,4addrf1O1O2Q1K!s6-g00@dS1Mg00AAS1N!v=/OQ1NQ1?!s%1!sB$O1S1PO1S1QO1S1RO1S1SO2S1TO2O2S1U!wD%i201ppB1120S1VQ1Vg00gOS1Wg00h^S1X!v-$F?S1Yg00ilS1ZQ1:p,2spO2S1[g00jVS1\!w\$S1]O2S1^g00H^S1_g00k4S1`g00lBS1ag00mPS1bQ!s%7g00moS1c!u0%dO1S1eO1S1f!s7%gO1S1hO1S1if3O2Q1_Q!t#$nNS1jp,2s1O1!s;%Q!s6%0!s61ra!vg$K_S1kQ1`!x$$3O3S1lO3O4p,3envp,1cfFfEg00o\S1mfHfGO2g0115S1nQ1:Q1^O2S1op,2tpp,2loO7p,5framep,1cp,2sEfGp,2mEfF!vD$Q1kg009eS1pg001XS1qQ1qO2S1rO1S1sO7p,6rd_eoffHg011[!yG%p,2DSp,2ISp,1gO4S1tO2Q1WQ1XfH!y3&g008W!sU9O1S1ug012gS1vg0145g015C!t&;wO1S1xp,3nxtg016NQ!s9%yg017!t`<zQ1t!tY,?jS1{!{r'CQ1q!w7$:e!to:3O1S1|Q1Lg018i!t1;}g01:7S1~fKO1p,4outpg01;J!sW:20p,3howp,5startp,3eofp,4pastg01<Z!s_;1g01=!tV;22p,3rstp,4skipg01?;!sQ;3g01@I!sD;4g01AV!sD5!vd$!sK$5S25g01B!vW8!u@$d0O5S26!s2%1OHO4!y/&IQ1YQ!xf$D3S27O2S28g01EEp,2niQ1Lp,2tip,2nop,2a!{-$op,2p1p,2p2O8S29!ss+JQ1YQ!sf$FSS2:O2S2;!|`'aQ!}|:!s%~!s%Zi!#5c$O1S2<!s1'!s$~!s$$S2=p,2jzO2Q!#3t'S2>O4g01GeS2?fKO1g01I>S2@fJ!s2$JGg01KbQ1Xp,2St!xk+Cl!y3+!#4R$!#3u&6clientO8Q1J!sN&2StQ1>!}4$p!}@'qO2S2AO1S2!#;w'q!sq%f6f5f4f3f2f1f0O7S2Cg01M5S2DQ1Xf5O2!#8r&12lopB1121i222t!#9#$2i232s!s2%3i241O!s1$4i251m!s1$5i261s!s1$6i271c!s1$7S2E!u%4!tk-Q!tU$NBS2F!tU$f1Q1ZQ1:f3O2S2GO4!td%!t^%!tX%!tR%!tM%!tH%!tC%!t>'H!t>D0>RS2IQ1r!s%$Eg00HBS2Jg00@GS2KQ1qQ1qf0O3S2Lf2O2Q2J!td&4O2S2MQ1{!sJ/NO2O2i282ivpB0128g00JSS2O!xE'!#=s$4O3S2PO3!uHUQ!uH7!uK-g01OMQ2Af4f3O3!x^&8f7!xb$!x`$O7!s<&9!s>$!xx&O7S2R!t]+!tc8i292O'!s2$9!to=S!zT5!w<0!tK&!t_-f0O7g01P8S2TQ1_Q1rg00E_S2U!vx&1Q2GO4Q2PO3f6f5O3g01QES2VQ1Xf7f6O3Q!zx%7O2!tL$!t0$;f:!uo+4!#=E+!s>$:!us$6Q1sO7!{T'!s+8!w^8i2:2m!v#%:!uy7W!uyA!u|-!tn%4f3!u|%Q1JQ2J!uf%!z$$2GQ2MO2S2XO2Q!v<'Q!v7+2!zI&5O2O4Q!y{36O3O3f8f7O3Q!vJ%9f8!vJ+9O2!tS&=f<!v/$!vI$O7!v+>!v22i2;3sp!v#%;!v?/!v9=Y!}G>!v6%!s=+!tl&:!zf/!zz+;!yQ&!s>$O7!}L,!xq$!s0$8O2S2ZO2Q!#3U$;Q2Z!s@&9O2!#D$&f>!uu$!yB&!us=i2<2O!us%<i2=2m!s2%=i2>2s!s2%>!v9/!v2:!v+2[!y?71;Q1CQ1rO1S2\Q1q!xf60!u?&2O2S2]O4Q1sO3!~P%!xX&5f4!|5$RRS2^!#3%%2^!w,&2^!sn%!|:19f2f7!zF&2Jf0!yl$2pB0121!s-&!s6'4O2!|]+9f8!|u0!vY6?3lo!y<%?i2@1X!s1$@!v;-!yA8_!v;5;Q2\!tG+4f3!xs$!#3H%!s{4!su2`!su0!s',!w<'!t,3!}Q2!uf-!s>'!#6J%!s>&:!s@/!u~4!ti+i2A2m!to%Ai2B2m!yA%Bi2C2m!yS%Ci2D2s!sJ%Di2E2s!sJ%Ei2F2s!sJ%F!uM'a!uM5!y^-;Q2\Q1Cg01RlS2bO1!uU25f4!u=%Q2X!#93$T7S2cf3f0O2Q2cf5f1!#>L+G1x!tE$G!#6J/!}U%6!}S$!xk6H2X!xj%H!u}-!|$/!xk&i2I2s!sP%I!s+$!x$+d!uY?2\Q1;!t^+7!#@i-!~u%2G!|;&1O2!uJ%3Q2]O2Q1FQ1=!u-$1f7f3O1!#<},!x%1G!u0-!zo5!t|2e!#?Y?!s%$!#=+1!yH'!#C_&!vp$5!u8$5Q!#@&,Q2JQ1Y!~E$2Q2N!#8p%Lf4!}^+8!#8R37O3!uM1i2J1n!tz$Ji2K1E!s1$K!s+$!#?hIf!#=t>!s%&2R!uD,:f9!uD,!#4y33Q1Y!uv$2!#4u&!#:C%VQ1Xf:f9!#:O':!#=s->f=!z;,!}<->f=!#7w%9!t836Q1Yf6!#;r%1sO3!#>9A!xl'J!vAF!#4o7gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sg01UFS2!{U'Xg00YoS2ug01VTS2vg01W`S2w!sF$O1!#Pf5gopsfQO6fPQ2u!sM$g01XjS2xQ!s},Q2uQ2vQ!snDUO6S2yf1!sq'Q!sl0g0000!sa3O3S2zg01Z1!t,Dp,1gg01[@Q1H!#VA+1\SO2O8f1Q2z!tC'g01]l!t@$1_6S2{!#ML7!#ME-Q1pQ2z!#L|%|p,2rap,2spp,2gp!#Zm&s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1!#[D'p,2mEp,2loQ1sQ1sQ2|g01`!#WV57dblocksp,7i!s0%Q1H!ts${!ty%f0O3O2O6i2L1r!~7$Lg01a\!uc4!#VC23zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!tV5!#]$'p,1gQ1uOAQ2U!tb&2Q1\!#b@$4f1OQf0O3i2M3ms'!tp$M!s+$Ii2N2g!s8%Nf0O7i2O3ms7!s7$Oi2P2!s2&PpB0000S2}!sL%Q3ms6!s@$Qi2R2!s2&R!sL%g01c4S2~g01d?S30Q1nQ1:g01eJO2S31Q1o!x=,fLfKfJ!sI%Q1uO2S32!s4'YQ1uQ!#dv%!s%%?!#hi%!#Tm%33O2S34O2S35!s['~fQO1O2fIfHfGfFfEfDfC!yAWfBfAf@f?OOfNQ31fMQ1GQ1;O1S36fOg01f^S37Q1XO1O7O7f0Q2EQ2sQ1JQ2HQ2r!}m3yfT!}E9!~3KYO6S3!|n$!wL$!wE%!w?/Q2~Q30Q!w$3Pf!u8$2Q!vC/U!vC$M!wE%!vK%!vCX!w#&OOfRQ31fQQ36fSQ!v62!v,$1JQ2QQ2q!up238fX!v6a]O6S39!v6UTfSfR!v63Y!v6$Q!vS%!v>%!v6X!vr&OOfVQ31fUQ36fW!v63!v,$1JQ2SQ2p!v639f\!v6aaO6S3:!v6UXfWfV!v63]!v6$U!vS%!v>%!v6X!vr&OOfZQ31fYQ36f[!v63!v,$1JQ2WQ2o!v63:f`!v6aeO6S3;!v6U\f[fZ!v63a!v6$Y!vS%!v>%!v6X!vr&OOf^Q31f]Q36f_!v63!v,$1JQ2YQ2n!v63;fd!v6aiO6S3<!v6U`f_f^!v63e!v6$]!vS%!v>%!v6X!vr&OOfbQ31faQ36fc!v63!v,$1JQ2[Q2m!v63<fh!v6amO6S3=!v6Udfcfb!v63i!v6$a!vS%!v>%!v6X!vr&OOffQ31feQ36fg!v63!v,$1JQ2_Q2l!v63=fl!v6aqO6S3>!v6Uhfgff!v63m!v6$e!vS%!v>%!v6X!vr&OOfjQ31fiQ36fk!v63!v,$1JQ2`Q2k!v63>fp!v6auO6S3?!v6Ulfkfj!v63q!v6$i!vS%!v>%!v6X!vr&OOfnQ31fmQ36fo!v63!v,$1JQ2aQ2j!v63?ft!v6ayO6S3@!v6Upfofn!v63u!v6$m!vS%!v>%!v6X!vr&OOfrQ31fqQ36fs!v63!v,$1JQ2dQ2i!v63@fx!v6a}O6S3A!v6Utfsfr!v63y!v6$q!vS%!v>%!v6X!vr&OOfvQ31fuQ36fw!v63!v,$1JQ2eQ2h!v63Af|!v6`p+01BO6S3B!v9Uxfwfv!v93}!v9$u!vV%!vA%!v9X!vu&OOfzQ31fyQ36f{!v93!v0$1JQ2fQ2g!v93Bp+01A!v<dFO6!v9U|f{fz!v92!w1%1O2fy!vY%!vD%!v<X!vx&OOf~Q31f}Q36p+01@!v?3fQ2gg01h3Q1JQ1F!#cU$iR!ue51gO4g01j_O3S3C!sT/kk!sN,g006!$'q:3DO3Q1LO3S3E!sf$JQ1KQ1LQ1}O2!s1$}Q1MQ!$6c%3Q1P!#Pl$FO2S3GO2O2S3H!x;$J!s\$tO2S3IQ1Fg003b!t=,O2g0050!s7,Q3DO3g007I!sK/O3S3JO2S3KO2S3LO2S3MO2Q1JQ3CQ3M!xzYGO!w,$F!ykdKO6S3N!ynT!yY$!{=$!x\&!yw4G!yw$~f}!zA%fyfx!ywX!z]&OOp+01DQ31p+01C!y}&E!y}2!vp%1JQ3EQ3L!}>3Np+01J!vQdOO6S3O!vQXF!u'$!u@&!vQ4KO1O2!uU$!v}2!ve%!v]X!wA&!v]%H!v]&G!v]&I!v]3!vT$1JQ3HQ3K!v]3!si$N!v]dSO6S3P!v]XJ!u'$!u@&!v]4O!v]'Gp!w11p!vq2!#b#V!wM,!vi%L!vi&K!vi&M!vi3!v`$1JQ3IQ3J!vi3Pp+01R!vidW!#8`Up+01!{o$M!u=&!vf4S!vf'Kp!w:1p!vz2!vfZ!wV3!vo%P!vo&O!vo&Q!vo3IQ3Jg01m8!#7w,uO2S3Q!s4$!$;h$0I>S3RO2S3SQ1TO2S3T!#6j%QQ3T!w+YX!#6j$W!wud\!wuZSp+01R!v3&!wu4X!wu'!yk$!}[%p!xN+p!x6,!wuZ!xj3!wu%U!wu&T!wu&V!wu3!w6$!sn$ptrQ1E!$M_10!$N+/S3U!sF1p+01\!$NOF2Q1IO3Q!$Lg&pB1120S3V!#m~&1cp+01]!sv&mf!vH$^O2!w'%!$Ie'!$AS$!sQ$Q1uQ1vQ!$G^&Q1yQ1zQ1tQ1|!#?'$Q1~f3O!$F5&Q!$Er?Q21Q!$E<1Q23Q24Q25Q!$Cr1!#?W'~f4O!$P=$!s2&!#@=,9O1S3WO2S3X!$:'$S2G!#}R$Si2T4Henv!s4$Ti2U4Hri!#yD$Ui2V5Hnull!s5$V!v,$!wa:Q1I!wb2Y!wb5]!sI2Z!we9Q!$S/'2O2S3[!ws9\!ws1^!t/&mQ3[p+01_!wt>^!wtG!tT,3O2S3]O1S3^!x,rf2f4g00R4S3_!uw84O2S3`O2!#4=$1KQ!$Us+!x\'!s6-Q!$U#$g01nQS3aQ1[!xl$7O1S3bO2S3c!yC'[!$@D%LQ3b!s1'g01oBS3dQ1[!s<$S3eO2S3f!#|+-S3gg00SJS3h!yr$SO2S3i!#6W&OO2S3j!t2'S!zK&L!te$!sf'k!s/'l!sN'!s\$mg00OcS3ng00T2S3o!t,%f1O3!#5?$i2W2HapB012WS3pQ3mQ3n!si'TO2S3q!y6-WS3rQ!tr%!{^%sQ!tg+3W!tg+3XO2S3t!ta'u!s/'v!t,&!tU%3W!tU,!tO'w!tO0!sn%x!tO1y!tO'FO2S3z!tO-F!tO,G!v8,{!s/'|!tL1F!tL5}!tL1GO2S3~!tL040f1Q3_g00TVS41g00U<!w4'O2Q3jeS42O1S43Q3{f4Q!s3%4Q3uf7!s3&5Q3kQ1q!$W[$U]S46O1Q1CQ46O1g00VgS47Q1qf1O2S48g00WcS49!$UB&XAS4:g00XeS4;!s;'YPS4<Q2uQ2ug00ZOS4=g00d4S4>Q!sL&Q!sG'Q!sB$[SS4?!sB:\7S4@Q1qg00^oS4A!t{$LO2S4Bg00dXS4Cg00]ES4D!sA$4O2S4EO4g00^OS4FO7S4GQ!t,9Q!t$$Q4EQ!sk$e?S4H!s7$!t4%OO2S4IQ12Q1RO1O3O4Q!sv%JO7Q1GQ2uO1Q!uK9!t?BBg00]hS4KQ4E!s|+L!ttFQ!to&IQ1:O3S4M!sd&O7S4NO8g00`4!sj,=O2S4Og00`Vf0f2!yA%aHS4Pg00ahS4Q!$5e$!s6$bHf0f2O2Q4QO3dg00c4!w2%f!uq$S4Ri2X4__ffpB212Xi2Y8__varmap!s8$Yi2Z5__wit!s5$Zi2[4__x1!{6$[S4S!su$!#57%f0O2S4TQ1Kf0!~9%4U!#5V$!{U$f!#5M$f1!}+$O2S4V!{`-[S4Wf0!#5j&@O1f;O2i2\7__arith!tN$\i2]7__sat69!s7$]i2^!s7&7!s7$^i2_!s7&5!s7$_i2`!s7&4!s7$`!s='a!s=&6!s7$a!se'b!s=&8!s7$b!t5'c!s=%70!s7$c!s+$U!#=\-Q3`O1S4X!#3%$4X!u\&e!vI$S!s+$T!s+$U!s+$V!s+$0f0O1!#=&5G!s16O3S4!#=25[!#AnE!sw0!#=&54Z!#=&0\!t#&m!s_-p+01]!#=2=\!#=2H!tz,1S4[!#=,oS4\O4Q3cQ3gQ3iQ3lQ3pQ3rQ3sQ3vQ3wQ3yQ3zQ3|Q3}Q40Q43Q3{Q44Q3uQ!#63%kQ!#6'1WES4]!}1&!#5y$!~|ZQ4KQ4B!~9&!sSECQ!~f-Q4OQ4R!}Y%!}M%!}D%!z=-LO2Q3tO2f!z^%\!zu%!{:%!{W%!{c/!{X/!{M/!{B%!s},4[!{4&[!}j+^eS4_!{:;i2d1on10112d0102111200!#W'$p!#PX&Cp+01@!#G%0!yW$!#G++!s5&!tC+`!#Jy<!#DE%!|40aQ3UO2Q!#J52!#E@'p+01`f2!{36!#Hc,3!#Hc,3!tZ-b!#H?&e5Hrout!s5$e!#H7Dp+01_!tw2cQ3YO2Q!#G92_!uK&!tw$aQ3[!tx4f1f3Q!#EQ03]!#ED73!#ED13!#ED'!|8`4SQ!#7V-?!#7V$!z:e!s+$e!wO,3^!wK%3^!wG+de!z7-e!#6K63ZQ4YO2Q!#5,2!#O~'!wR4!xx4!{J&!t30!{?9Hp!{?'DO3Q4`Q1EQ4aQ3Z!xp'q!{7&_O1Q1L!$z#%!s;'^!s;&S4e!#U,$IQ4cg00OES4f!#7h:!yj,!#8:5f!#819g!v&1`!uz&mf!u<$a!#8$=`!#S&G2!#S&t4b!vb/!#M?$!vJ$h!vb0d!s>+iO2i2f4Hp!#Rg%f!#S1$!}h%!#Ry&g3rin!x@$g!y84!}0+!#;?1`!v=>_Q1uQ4\O4Q4^g01ob!tk&4[!td&j!t|0c!t|+k!}x$!#Fy&lO3!tc$f!#6[5+01`f0p!#`-&Gp+01Df3O:i2h1H!sK$h!{c$4aQ!yMFQ!x{<p+01bf1!#5p@2!#5p,2!#5p'!{^$i!wt,3!u^&O2i2i5Hp!#6%&i!wT-ei2j4!#6C$012j!wU=p+01a!}gA^g020<Q4kQ4jQ!vl+i!}}0+01_!vf%I!vf$f2O9!v\,n20010!s#$211000!s'$!uN$e!x10]!uQ+f!#3b9p!#\e5p+01FO8!$cI$!sT$!$K$%ZQ1:Q1oO2S4mO4g00L?!yV$mQ1q!sT,^!sT$f0O4i2k1z!u,$kf0g020VS4n!#V2&8O1S4!sr$pg0213S4qO6!sl,]!tB%4p!#A`bq!#Ac2Q48!#AY+!#@m=g00\bS4rQ!#Ln%!#NV$]O2O3g022MS4sg0234S4t!sI0!uK%uO3S4v!#A}'!#AN8!v:$[!s~$!w|%Yf0!t1$Q4nf0!sp&wO!$UK$[f0Q1[O1S4x!#:]d!t?'^Q4pO3!}B$qQ4p!x70`!x7+!x2&1Q1^f0!wl/_!y0&^O4f~!yx'a!sc$!yx&!s8$b!yx6JO8!$YZ$!sT$O2g023W!#i4Uc!#i}$b!#i}cg!#i}?g024iS4yQ1u!uj&!$[//Q1uQ28!$[&%S4zg0268S4{g027LS4|!$n,,;!wB$;f3!#jM/gO1O2!#Y|,!s++i2l2a!#Z6$lQ1>Q1Wg028\S4}f0Q1ug029iS4~!#;;@p+01eO1!#9~,20g02;8!v-51gO4S5!#;_%g02<F!sJ;1!#;}L4Q25g02=US52Q1<Q1f!%,1&3S53Q!s;'g02>4Q1<Q2<!sF+O3S54!#<[&J!zJ&:!$YJu!#9U'!{&$OJ!#o_<!#Hn$p+01\!#o_5c!#o_&[p+01Zp+01Yp+0!{O%Wp+01Vp+01U!ts[Tp!#q20!#o_$`!#o_%_!#o_%a!#o_+g02>R!zv,!y>8}!x:QQ51Q53Q!w_+!#7I~:!#7I8G!#^D+GO8!#6`D4T!#[C%1!$eW,!#6T%ufD!#J2f!u|dq!v&6g00VIS55!u:$7Q1qf2O2S56f1!s5&3O2S57O4S5!vSE!#T|?!#;0'!#cS$!%C=%2S59O3S5:Q4K!sA'?!sA+;!#ax&5<!wV+5<!wVCi2m4__x!$mV$mi2n4__x!#A>$n!v#,2JQ1Yf0f!t7$=!%/-'Yf1f2O2f3!x61!s+$!%2$$nf0!{R%3!{]%4HAloO4!xOf!#I>,!~J'!#Jj+Q!#64&p+01P!#4P7!#3C0p!#4_+!#35~!#350p!#5>0p+01Lf1!zyj_Q46g02?oS5>g02@[S5?Q1qg02ADS5!y}$1dO2S5AQ!s?$Q!s:&bQ!#65$!s6'cO2S5BO3S5CO3g02AmS5DO2!|&'O3!#30'!{[c!#C\$N!%P@1!%Ke,3!s+-RO!%<3<5EO2S5FQ!#jv/5!#4T,!tlWE!su$t!vH$9Q5;!#lv'!s}a!uk$3WO2S5HQ4KQ!}}+!s},!teOH!te+O8O8!~[C!~S%!~K65Ef0O2S5I!%3U$4nf!~C$!~U%3Wf4!s0$f3Q4nf4!u5$!$vI9!~l68stack_ofg02BYS5JO1Q1[!#Ec$,4Hlo0p,5HlenEp,3HslO6!#34e!#;[~!#;[8J!x/,J!#;[GU!#oO$!#|-+!#K1,p,5Hsp63!#;afg02C!#R{&L!#6E+!#6;%p+01HO5!vO~!vO;N!vO,N!vOCS5!%B8$!#s,&0O2!#sI$!#VV%!#s,15Lf0!u`&oO1fB!#?H~!#?HG5KQ!tb-nO1fA!tbgf5f0OyQ2xQ!#M4,4zQ4{Q!#LfEh!#Lf:!#L`-Q!#L[%Q!#LVFf!#=4'eO1!#=,-Q!#KxR!#Fa/!#KB~!#<x'`p+01bf0OK!%;?0!s/~!s/F!%4e$JQ1FQ2xfA!#M/%!x4%4{O2S5M!#M:/f?f>f=!#M1$!%@6%!%6n&5!v=W!%5r'OS5Np+02!$|J&4|O2S5Op+021Q36f0Q37Q4}O1O7O!$T@';f<!z0/25!z0%Q1Jg02EIS5Pf!x$$p!xF+!x7%O5S5Q!~L$F!z>$!#X9+S5R!t'$!zVP26!zV'25!zVs!tt$TQ4zp+023f0!us%2VQ4}!s8,2D!t}$O2S5SO2!s$/!{=%O2i2o2t!%%;$oO2i2p2t5!s4$pO2i2q2t!{g%qO2i2r2t!#I#$rO2i2s2a!#Y&$sO2i2t2a!sl%tO2i2u2a!sl%uO2i2v2a!sl%vO2i2w2a!sl%wO2i2x2a!tZ%xO2i2y2a!$'E$y!tp&lO2i2z2t!s4%zO2i2{2t!sJ%{O2i2|2t!#3=$|!#[HXf!#\9$e!#\9cjO6S5T!#\<=f2O7f0Q!~<~!~<[CQ2~Q!|t%4Q!|i%3!|iL7!|i+Q!|I%!|7X8!|7+7!|7~025!|74!s8%!|,;!s-$o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&wO!{I+!s-$!{C-!s-$z!s-&{O2!y2~!y2YD!#8H%!#8=2@!#8=z!wZ$!zD&4!zDL8!zDh9!zD+8!zD~026!zD46!zD~!zDS!#5V15Tp+01i!#5wcnO6S5U!#5w>6!#5w~!#5wG!{b1F!{b:B!{b~27!{b&6!{bL:!{bh;!{b+:!{b~028!{b48!{b~!{bM!z3~!z3PG!z3:Cf?!z3}8!z3&7!z3L;!z3h<!z3+;!z3~029!z349!z3~!z3K!#6g2Up+01m!#6gb22O6S5V!#6g>:!#6g~!#6g>!{Q1I!{Q:EfA!{Q}:!{Q&9!{QL=!{Qh>!{Q+=!{Q~02;!{Q4;!{Q~!{QE!yz~!yzGJ!yz:FfBf>!yz{;!yz&:!yzL>!yzh?!yz+>!yz~02<!yz4<!yz~!yzC!#6E2Vp+021!#6Ec6O6S5W!#6E>>!#6E~!#6E5!{@1L!{@:HfDf@!{@{=!{@&<!{@L@!{@hA!{@+@!{@~02>!{@4>!{@~!{@=!yi~!yi>M!yi:IfEfA!yi&=!yis>!yi&=!yi>=!yi0A!yihB!yi+A!yi~02?!yi4?!yi~!yi;!#5{2Wp+025!#5{c:O6S5X!#5{>B!#5{~!#5{+!{/1O!{/:KfGfC!{/&?!{/s@!{/&?!{/>?!{/0C!{/hD!{/+C!{/~02A!{/4A!{/~!{/5!yX~!yX5P!yX:LfHf!%@?%f@!&9F%!yXlA!yX&@!yX>@!yX0D!yXhE!yX+D!yX~02B!yX4B!yX~!yX3!#5Y2Xp+029!#5Yc>O6S5Y!#5Y>F!#5Y~!zv2R!zv:NfJfF!zv&Bf>!zvqC!zv&B!zv>B!zv0F!zvhG!zv+F!zv~02D!zv4D!zv~!zv,!yG~!yG+S!yG:OfKfG!yG&Cf?f;!yGoD!yG&C!yG>C!yG0G!yGhH!yG+G!yG~02E!yG4E!yG~!yG'!#572Yp+02=!#57cBO6S5Z!#57>J!#57v!ze1U!ze:QfMfI!ze&EfAf=!zeoF!ze&E!ze>E!ze0I!zehJ!ze+I!ze~02G!ze4G!ze~!#4~q!y61V!y6:RfNfJ!y6&F!#;@%!y6lG!y6&F!y6>F!y60J!y6hK!y6+J!y6~02H!y64H!y6~!#4m2Zp+02!%mBc2FO6S5[!#4m>N!#4mm!zT1X!zT:TfPf!%\^%!#`>$f<!zTmI!zT&H!zT>H!zT0L!zThM!zT+L!zT~02J!zT4J!zTx!x}uY!x}:UfQfM!x}&I!#:e'!x}jJ!x}&I!x}>I!x}0M!x}hN!x}+M!x}~02K!x}4K!x}v!#4K2[p+02E!#4KcJO6S5\!#4K>R!#4Kd!zC1[!zC:WfSfO!zC&KfG!#Ik%!zCjL!zC&K!zC>K!zC0O!zChP!zC+O!zC~02M!zC4M!zCp!xll\!xl:XfTfP!xl&L!#:2,!xlhM!xl&L!xl>L!xl0P!xlhQ!xl+P!xl~02N!xl4N!xln!#4%2\p+02I!#4%cNO6S5]!#4%>V!#4%[!z21^!z2:ZfV!&PU&!#]6$!#Hn%!z2hO!z2&N!z2>N!z20R!z2hS!z2+R!z2~02P!z24P!z2h!x[c_!x[:[fWfS!x[&O!#9W/!x[fP!x[&O!x[>O!x[0S!x[hT!x[+S!x[~02Q!x[4Q!x[f!#3_2]p+02M!#3_cRO6S5^!#3_>Z!#3_R!yy1a!yy:]fYfU!yy&QfM!#Gq,!yyfR!yy&Q!yy>Q!yy0U!yyhV!yy+U!yy~02S!yy4S!yy`!xJZb!xJ:^fZ!&_A&!#Zr$!#8|+!xJeS!xJ&R!xJ>R!xJ0V!xJhW!xJ+V!xJ~02T!xJ4T!xJ^!#3=2^!{}%!#3=bVO6S5_!#3=>^!#3=I!yh1d!yh:`f\fX!yh&TfP!#Ft-!yheU!yh&T!yh>T!yh0X!yhhY!yh+X!yh~02V!yh4V!yhX!x9Qe!x9:af]fY!x9&U!#8I0!x9X5!x9/V!x9&U!x9>U!x90Y!x9hZ!x9+Y!x9~02W!x94W!x9V!~s3_!vQ%!~scZO6S5`!~s?b!~sA!yW1g!yW:cf_f[!yW&WfS!#Ew-!yWX7!yW/X!yW&W!yW>W!yW0[!yWh\!yW+[!yW~02Y!yW4Y!yWP!x$Hh!x$:df`f!%Rp%!#Wj$!#7n+!x$X8!'>#%!wx$Y!x$&X!x$>X!x$0\!x$h]!x$+\!x$~02Z!x$4Z!x$N!~Q3`!vQ%!~Qc^O6S5a!~Q?f!~Q8!yF1j!yF:ffb!&vq&!#V~$!#Dz+!yFX:f6!yF,[!yF&Z!yF>Z!yF0^!yFh_!yF+^!yF~02\!yF4\!yFH!wo?k!wo:gfcf_!wo&[!#7;0!woX;f7f3!wo'\!wo&[!wo>[!wo0_!woh`!wo+_!wo~02]!wo4]!woF!~/3a!s_$!~/dbO6S5b!~/?j!~//!y51m!y5:ifefa!y5&]fY!#C}-!y5X=f9f5!y5'^!y5&]!y5>]!y50a!y5hb!y5+a!y5~02_!y54_!y5@!w^6n!w^:jff!''A&!#Tb$!#6`+!w^X!#g6$2!w^%_!w^&^!w^>^!w^0b!w^hc!w^+b!w^~02`!w^4`!w^>!}e3b!yO$!}edfO6S5c!}e?n!}e%!x|-p!x|:lfhfd!x|&`f\!#C$-!x|X!#tB$4OOS5d!ud%!y#%`!y#>`!y#0d!y#h!%u-'2d!y#~02b!y#4b!y#8!wP,q!wP:mfife!wP&a!#600!wPX!#e-%!}N%b!wM&aQ36f1!wM9a!wM0e!wM-Pf1p!%Lz7!uo$FQ4}!sG$!%Lw%!wt,1!wtK!%TL'2e!wt~02cf1!wt2!s8%!%Lt$1!wy2!}t2c!tn$!}tdjO6S5e!}t?r!}t%!yD$s!yD:ofkfg!yD&cf_!#B_-!yDX!#rI%OOS5f!|D$!yG&cQ36f3!yG04f!ur$!te8pflfh!te&d!#3W0!teX!#`}%!{'%e!tb&dQ36f4!tb,Q2x!{+,e!{+0i!{+%S5g!{/&!tA$!{/?5!{/75!{/Kj!{/+i!{/~02gf5!{/2!s8%!{/%5!{,/S5h!{25e!tq$!{2dnO6S5i!{2>S5jf1O!'jl%i2}3ms!%TI$}!wx,d!wx0h!#3~/4!wuC4!wu74!wuKi!wu+h!wu~02ff4!wu2!s8%!wu%4O!#8y35gQ5h!w{:5!#S@:rfn!'A[&!#SL$!#Cd+!}3X!#qv%OOS5k!yy$!}6&fQ36f6!~r-!#4]%1;fg!x:0k!x:08!x:C8!x:78!x:Km!x:+l!x:~02jf8!x:2j!+#r&4}f8!x84P!#iY$!uo?9!uo79!uoKn!uo+m!uo~02kf9!uo2k!'o:&4}f9O!#<#;i!tj$!#3sb32O6S5l!#3s=!{}:vfr!'GJ&!#Lk$!|#,!{}X!#\{%!#:2$k!{z&jQ36f:!{z25P!#hl$!xj62^Q1D!s%$!x[$=Q1^!+??,i!%sM$lO3S5mO4i2~1j!u`$~!yK,=!yK7=!yKJ32!yK'31!yK~02of=!yK2!s8%!yK%=!yK=l!tj$!yKd6O6S5n!yKUzfv!'J_&fn!yM1!yKX!#Sh%OOS5o!u|$!yN&nQ36f>!yN/!#;r$f0!y3,?Q1^Q5m!vx&!xk$@!xk7@!xkK5!xk+4!xk~032f@!xk1!s8&!xk%@!#6#0!uO%A!uO7A!uOK!%p\'3!%p\~033fA!uO2!s8%!uO%A!{:;n!th$!{:d:O6S5p!{:U~fz!'O`&!#>j$!{<,!{:X!#[~%OOS5q!uz$!{:%32Q36fB!#5b1!xM%C!xM7D!xMK!%eT'3!%eT~036fD!xM2!s8%!xM%D!zt/!u8%E!u8K:!u8+9!u8~037fE!u82!s8%!u8%E!z]9p!tf$!z]d>O6S5r!z]Tp+01Cf~!'T/&!#=M$!zb,!z`X!#F|%OOS5!ti$!%di%36Q36fF!#F@2!x9$G!x9K!%]0'3!%]0~03:fH!x92!s8%!x9%H!#6?,!sX';fI!sX2!s8%!sX%I!xi7rp+03!$y?c3BO6S5t!xiXG!xn&!xl&z!xn1!xlX!#Ck%OOS5u!u|$!xl&:Q36fJ!#4N2!v\'=fK!v\2>fL!v\+L!w4+!sD'?fM!sD+M!vx5tp+03!$oJc3!']fG!vu6K!vz,!vx&~!vz1!vxX!#A@%OOS5v!uz$!vx&>Q36fN!vx3!vH'AfO!vH+PO2g02F[fQ!|c$!|V$F!|`+EO1f9O5Q!+_l$QQ!&q8E!sg4!&q>lfQ1;!#R6-3FO1O2Q1;!x9Y!'\}$3!'\}c3K!y&ZPp!'L[&!'Up%!&m'$@f{fwfs!#b9$!y,X!#bg%O!xz$!%1x%3CQ!+-u&!y&'i302b0pB0130g02H7!v4$!v2&!&d%,3SO4S5wg02IT!u}6!+87$!+7a61gO7O4g02JkS5xQ1rQ5w!+D>2!&gp$!tE&O2O3O3g02KB!s6$!yY$fS!sJ&H!w|%2S5y!#LD'7f3f2g02LaQ5yQ27f0!'0InQ!'0Dm!&NU$3O2S5z!'0OG5z!s^,!&Qz/Q!&QM+{O2S5|!'0qM33O!&N0$3Q5{O2!'0yr27!t,%27Q3RO2O2eO4O:!+GK'!&m[%3FfSQ5y!{w%!+tl8!xl'!xq'p!+to$sO!+_7-!sP'GfT!y9&I!y>$!&w>3!t%3G!z1,fT!t%,!~]YI!#3N$H!#3NcM!#3NYRp!'Y5&!%0N%!#5{/IO!&i$%Bf}fyfufqfmfi!#3^We!#ug$!#3^$!%6q%3EQ36fU!#9b0!we1IfV!we&Kp+03J!weDJ!s'+I!+0a$!we%g02N>S5}Q1X!#>b%JfXQ28Q29p+030f<f8Q4fg02OXS5~g02P7S60Q2:O1Q!s6%WS61Q4zQ28g02QlS62f0!+Sm$012Jg00RNS63!+R8'Q28Q62Q!sj&O1S64O2S65!'`S$66!{Q$8Q28O2S67O2S68Q3ng02RLS69Q68!sp/g02S7S6:!|6$:O2S6;O2S6<!ss&=Q67O2g02STS6>Q66Q67Q!s<$g02T<S6?!&YC+1qf!&AB$G!s4%!&_l$TaS6@Q2Jf1f0O2O1i311ypB013!#lZ$GS6AQ65Q6<g02U?S6B!&Z@+!s%,Y!t+/!s1:Y!sS&3_!tH%Ue!tS+VH!&fC$0O2O4!$&_%!&DP$JS6C!vL%!',H%28O2Q64Q6;g02VlS6DQ5~!tX,62Q62!tP:5~!sj&!x/&2!uW'E!ws'Q6;Q6DQ1q!sz,60!si/!t&$Q!wU$f0!sg,Fg02WQS6GQ2:Q2:!ty':O2O<O<OBQ1uQ1u!'/Z&!x$$HO<Q6@Q67O1O6g02X>S6I!xT'Q1!'wv$K!s7,F!tG$;Q2:O3!#FC%JQ2:!'A5$!sD+!''a$O2!s2$q!#:t^p-0!vt'!#:}1!&n7$!&n,$!#;0$O4S6JQ!'SN+ZoS6K!#:C6g02X`S6L!sB7f4O6S6M!#:}A:Q4KQ5:!#:[C!w`$!&b7%i324__p!{6$32!uO-Ef2Q2JQ5=Q5=O2O2!&a_232f0!}@+f;O2!x&$Q27Q1uO3!#;I,c!#:},a!#;CFi33!'Mk%1pB2133i343z!'Ne$34i353H!s3&5O4g00P\S6NO4Q!#47&Q64O3eg02YDS6OQ29O1S6Pg02ZV!,%aK6QO6O:!#Hu%!#5i%O4Q!#6%-KfYQ2;Q2>!#6%$=f9Q!#5?-1YQ34!&jI3!,7#&S6RO1S6SO1S6T!s7%UO2S6VQ62g02[iQ2=!&lF$6WO1S6XO2S6Y!|,&ZQ2JQ34Q6VO2S6[O2S6\Q3nQ69Q6\!tP,6V!tS$W!'9?$6]O2S6^!si&_Q6[O2Q6>Q6ZQ6[Q!s7$Q!#5h<6AQ6YQ6^Q!#59^6CQ6VQ6V!#3p&VO2Q6XQ6]Q!#4WM6EQ6W!sZ$BQ5~!s%&!s`'g02\@!se&62Q1Yg02\`Q2=Q3W!tD&!'ad$cQ1LQ4lOBO<OBS6!'@Y$uQ!#4$'[O1O6!&e7}!~a9!&yhG!s+/EQ5zO3S6a!#FT%!y[%bO3S6c!sJ&5HQ4BO3O3S6d!&p|/!t;A6aQ4KQ6c!#3SI!ue$!{a-1Yf0!#Hj$6e!td&fQ!zA%g!+n6$JQ6eQ6f!#3a+f0Q1uO1S6h!#3C,!#GfYO4Q!~q$1J!#>n,;Q!|U%i!#4X%!#?P$;O2O2Q3nO2e!#3H&;!yU$OQ2>!}P%jO3e!~k+!~S&O4g02]Cp+03LfZ!~q&0f>f:g02^b!+l?&!#:$$L!#Bu$2!t[&3S!+lI,!t[$O2O2S6k!vj$8Q1r!tX'NQ4nQ2L!sU$!#B2%!sE$1p!|8'k!sQ&!,,y'1O3S6l!s^$K!s9,Q6l!sh%!#q9&!|?%!tm%!sN&!+je+1f0O4S6mO3S6n!u24!t9'Q6mO!#Lk%6n!u=+!#5[-f2Q4n!'#f$S6o!#8q%S6p!#4n$f!sV%3n!|vMg02_BS6q!'o9'6rg02_cS6s!#=~%3b!'Gl$6tO1!s9&1[!~g%`<S6uQ3bg02`YS6v!sk,wO2Q3e!v?,S6xg02a6S6y!sK%Q3_Q41g02a!{%$z!'l\&bO2eO3S6{Q1JQ3fQ1KQ3e!s=$O2S6|Q6Ng02bCS6}!t;,~eS70Q6~f0!uq$mf5!'';$i361apB0136Q3mQ3~pB1136S71f6Q42O1Q3{f3!sZ&:!sZ%!sU-x!sU'2f;!sU&uf6!sU&?!sU4q!sU'3f@!sU&!#@e-!#@h5!&r|D!#Ty8!#@`95O6S74!#5_]5;Q5|O3!#5&M59!&}T/O7!&}X,!#77]E!&}r+4EO3!ta%!&~b+!uAJz!uA2O7!&~XN!#CE3qQ1Jf!}@05{O2!#6y%!}I%!#fo$!sG'!'#$%1O!'2K%!s=&3Q33O!s=&!&~p:!#D=,fE!#35'ufEfFfDO5!#7u3bi372zhpB2137!#7i,a!s8-!#8;,37!tt,<Q4nf;f<!u2%!#7m%34!s7%ei382H!#Dc$8i392H0!s2$!'m&$h!sx,!#YuC!#93,!#4\$28!#4\'!#8w'f2Q6oO3e!#7$1!,6y,f1O4S75O3S76!#78-Q75O3Q76O2O3ei3:3Hx!#Pe$:p!#Pk,!#OZ$n200!'\D$012112k12k!}~&!#a/1g02cX!#X\4!#a~96O3g02dgO6O7Q2?fZO1p+02Hp,!+uC&+03N!s'%,2m!s5$M!+\f$pQ1!$,Y$f3O;!,RA3!sY,!sT,O7Q1rQ5xQ1rf0g00=F!#c}T3S77g02fGp+03S!v;$!#;X$h!#;^+77!t3&1!v;6gdS78Q2AQ1kQ2AO1S79g02hAS7:!sy$!,UM&!{M-8!'h/?3S!'f6/!'h+73Sp+03R!#ZM%U!'h+6!']e0p+03WO!'aI%4hO!,U-&c!#mBJXO1Q1~f5!#m?m!#h9AYf!{0$!,Dy&!up'Xfe!sG&Z!,<a$!um1!#``Sf8!#aN$!$q^c3^!#aN?S7;!#aQ<!'\n+[!#aQ1f8!#aN&Sp!+<1&!#tS,f~fz!#aZW!#u%%!#aZ$W!#aZ%VQ36ff!#n:0;5Henv1pB113;i3<4HinA!s4$<i3=3GH!sA%=i3>2H!#7[$!,?v$!'_a/!s+$Vp+03Q!{`>T!{`2!'nm53T!|1&m!u#&!'nm4Q4d!{a3XO!'j+/4X!#ZU%!{l&d!{lK!%2l$!+67+5O2!{w~!{w2Z!tF,6O2!|&7Yff!sR&[!sR,7O!~|5p,4FREEQ79Q!#4U$\O1f8Q6u!ua$OO2S7<O4g02iZS7=!,/QD2ug02k4S7>g02lLS7?O1p,9c!'=G&Q7?O1Q!#5~$79Q1_Q2AQ2U!xy'qf8Q7<O4!t[,O3O3!}-G!u],8O2O6Q1s!v[4!tD+!t'2u!s@3]O1O3S7@!}f%!,D/3!s%<FQ1;f7!}h%!'tQ&!&8U%!sq&!s+I12l!sD;!#4J'!tY%3n!sO;S7AO@g02mdS7B!#4rQ!vj,9O2S7C!#5n$[Q!,5BF2u!#5,2!#4v$!#4JV!{4'[fh!$:]%!xC6@!x18^O!+:c'Q7AOO!#7zc`O6S7D!#rMWep!'8_&]!#7z1Q7CO1O2S7Ep+01Up!'O8&Mp!'mB&!s?$A!+YMYxftfpfl!#8%$!%1$%3XQ36fh!#8%+f!u&J!tr~pfl!tp$!tm$fh!xe+!xc$f1Q3_!$+w'!|e'9!vV%F!#kG%;Q7EQ7FO3e!'is0J!yN%4nf0!#443O!$s5&k!'S5i!'S8%Q5>!'Rm0eO2!s7'AQ5BO3O3Q!'R^:!#lN$!'[e,4O2f2!#l[+f1Q57O4!#S2B!'Q`p!'[n%5O2S7G!'Qki!#R:$uQ5;!#QO$7G!s}g!'R_$!sr6!udK!uj,uO3!'TQ-!'Rj$!#S:Ni3?4__x4pB013!#ip&!s%%!'Rs/4O2!#Rm&Q4o!x_$5!#Q/%Wf6!#SW$4Q4nQ4nf5Q4oO2!#>4$!'S37!s+%!#SG6?!'S?/Q5J!#=/6!'SK=f!'SQ%!+?G$!$,U`4mQ4qO6S7Hg02o7S7Ip+03=OZ!#7M/!#9d~!#9d=^fk!#9d<!#9\0`!#?%;a!#9v/f!,[g$R!%Bn9!s/~!s/=AQ1A!s/$BQ1!,`#$!%-E0C!$R'9Af@f?!$:]%!,c@+9f8f7!#8OW!,V}%OOf2g030TQ5MO1S7Jf!'Iz+!'o_$S7KO3S7LQ1JQ2@f1O1!$2v/fDf0!wL243!#CO$M!#J621J!$-@141fDf~f0Q1o!#VM%Jg031cS7NQ1X!xu5MO3f~f0O4Q3nO!$YD'!~V$:O2i3@3fc'!~W$@O2i3A2F!s4%AO!%Cp1!s-&!&hfe!s-$!'?^5!s-$!'GiX3bO6f3Q2}!'F_~!'F_R!zvCEQ!y>%O!y>;F!y>55!y>%P!y>E3fF!#@|$!yA/Q!y<:PO3!sS&!y?:p!y8&p!y2~!y2?!x4~!x4B!x=L!'=@<!#45{Q!#4'5O3S7Q!yh;G!yh56!yh%R!yhE4fGp+01B!yhHR!yh%B!yh~!yh_!#3lXfO6f7Q2}!'DT~!'DTI!zLCH!zL:D!zL~!zL:S!zL;I!zL58!zL%T!zLE6fIp+01D!zLHT!zL%D!zL~!zLY!yW~!yWb!';_>!yW~!yW7U!yW;J!yW59!yW%V!yWE7fJp+01E!yWHV!yW%E!yW~!yWW!#4uXjO6f;Q2}!'Bb~!'Bb@!z;CK!z;:GfC!z;~!z;8W!z;;L!z;5;!z;%X!z;E9fLp+01G!z;HX!z;%G!z;~!z;Q!yF~!yFY!'9~F!yF~!yF/Y!yF;M!yF5<!yF%Z!yFE:fMp+01H!yFHZ!yF%H!yF~!yFO!#4SXnO6f?Q2}!'@p~!'@p7!z&CN!z&:JfFfB!z&~!z&6[!z&;O!z&5>!z&%\!z&E<fOp+01J!z&H\!z&%J!z&~!z&I!y5~!y5P!'8EH!y5~!y5,]!y5;P!y55?!y5%^!y5E=fPp+0!,#j$!y5D^!y5%K!y5~!y5G!#41W42O6fCQ2}!'>~~!'>~-!yqCQ!yq:MfIfE!yq&A!yq~!yq-_!yq;R!yq5A!yq%`!yqE?fRp+01M!yqH`!yq%M!yq~!yqA!x|~!x|G!'6dJ!x|~!x|'a!x|;S!x|5B!x|%b!x|E@fSp+01N!x|Hb!x|%N!x|~!x|?!#3gX6O6fGQ2}!'=4~!y`FT!y`:PfLf!%+-&!%dU$!y`~!y`%c!y`;U!y`5D!y`%d!y`EBfUp+01P!y`Hd!y`%P!y`~!y`9!xk~!xk>!'5'L!xk~!xk%e!xk;V!xk5E!xk%f!xkECfVp+01Q!xkHf!xk%Q!xk~!xk7!#3EX:O6fKQ2}!';Bx!yOCW!yO:SfOfK!yO&!&ew&!yO~O3S7g!yO;X!yO5G!yO%h!yOEEfXp+01S!yOHh!yO%S!yO~!yO1!xZ~!xZ5!'3JN!xZ~O3S7i!xZ;Y!xZ5H!xZ%j!xZEFfYp+01T!xZHj!xZ%T!xZ~!xZ/!~{Y>O6fOQ2}!'9Po!y>CZ!y>:VfR!-L3&!&eL,!y>~S7k!y>;[!y>5J!y>%l!y>EHf[p+01V!y>Hl!y>%V!y>~!y>%!xI~!xI+!'1iP!xI~S7m!xI;\!xI5K!xI%n!xIEIf\p+01W!xIHn!xI%W!xI~0!'8@4!~YJBO6fSQ2}!'7^f!y,C]!y,:YfUf!,uu%!&vD/!y,~o!y,;^!y,5M!y,%p!y,EKf^p+0!,:@$!y,Dp!y,%Y!y,|!x8~!'00R!x8~q!x8;_!x85N!x8%r!x8ELf_p+01Z!x8Hr!x8%Z!x8z!~7YFO6fWQ2}!'5l]!xtC`!xt:\fXfT!xt&!&u>/!xt}s!xt;a!xt5P!xt%t!xtENfap+01\!xtHt!xt%\!xtt!x#u!'-OT!x#|u!x#;b!x#5Q!x#%v!x#EOfbp+01]!x#Hv!x#%]!x#r!}mYJO6f[Q2}!'3zT!xcCc!xc:_f[fW!xc&!&t8/!xc}w!xc;d!xc5S!xc%x!xcEQfdp!,Uk$!xcFx!xc%_!xcl!wnl!'+n~!'+n-!wnFy!wn;e!wn5T!wn%z!wnERfep!,^C$!wnFz!wn%`!wnj!}KYNO6f_Q2}!'20K!xRCf!xR:bf^!-n7&!&s20f:!xR{{!xR;g!xR5V!xR%|!xRETfgp!,'m$!xRF|!xR%b!xRd!w]c!''5~!''50!w]D}!w];h!w]5W!w]%~!w]EUfhp+01c!w]H~!w]%c!w]b!}%YRO6fcQ2}!'0>B!xACi!xA:efaf!$wk%!&r+0f=!xAX9!xAD80!xA;j!xA5Y!xA$81!xAEWfjp+01e!xAG81!xA%e!xA\!wLZ!'%T~!'%T2!wLB2!wL;k!wL5Z!wL%3!wLEXfkp+01f!wLH3!wL%f!wLZ!|_YVO6fgQ2}!'-L9!x0Cl!x0:hfdf`!x0&!&p~/f@!x0X<f8!x0C4!x0;m!x05\!x0%5!x0EZfmp+01h!x0H5!x0%h!x0T!w;Q!'#s~!'#s4!w;@6!w;;n!w;5!%88$87!w;E[fnp+01i!w;H7!w;%i!w;R!|=YZO6fkQ2}!'+Z0!wwCo!ww:kfgfc!ww&!&oD/!/?WY!'bg$!ww@8!ww;p!ww5_!ww%9!wwE]fpp+01k!wwH9!ww%k!wwL!w&HpQ2~Q5d!up=:!up;q!up5!/r#$8;!upE^fqp+01l!upH;!up%l!upJ!zaY^O6foQ2}!'%V&!vT@r!zX:nfj!/0q&!&k&0!0$|$!zXT!']z%!zX?<!wf;s!wf5b!wf%=!wfE`fsp+01n!wfH=!wf%n!wfD!vq?s!zG$ff3!u_;>!u_;t!u_5c!u_%?!u_Eaftp+01o!u_H?!u_%o!u_B!z?YbO6fsQ2}!&}y&!vC7u!z6:qfmfi!z6&e!'+P0!z6X!#c/%OOf5!wU;@!wU;v!wU5e!wU%A!wUEcfvp+021!wUHA!wU$21!wU<!v`6v!y}$kf6Q7Jf2!uN6B!uN&2!uN3w!uN5f!uN%C!uNEdfwp+022!uNHC!uN%2!uN:!yuYfO6fwQ2}fv!yu%!v2-!''7:tfpfl!yl&h!''90!ylX!#_H%OOf8Q7Jf4!wD6D!wD&4!wD3y!wD5h!wD%E!wDEffyp+024!wDHE!wD%4!wD4!vO,y!vO:ufqfm!vO&i!}?1!vOX!#SI%OOf9Q7Jf5Q!'6_&!vO,F!vO&5!vO3zf1!vO3i!vO%G!vOEgfzp+025f1!vOFG!vO%5f1!vO0!zeYjO6f{Q2}fz!ze%!w6${!w6:wfsfo!w6&k!'PB$!#D=&!w6X!#\v%OOf;Q7Jf7Q!'4N&!w6,H!'4Q?xftf!%Ce%!'A4$!|B,!t_X!#Ob%OOf<Q7Jf8Q!'4K&!t_%S8I!'4N%2@f9!xp3~f5!xp3m!xp%J!xpEkf~p+029f5!xpFJ!xp%9f5!xp-S8K!xs[nO6S8Lp+01@Q2}!'2C+pB012!%59&8!uf3}f4!uf3l!uf%M!ufEjf}p+028f4!ufFM!uf%8f4!{X1!wO,8!/1k2!uE,Q2~Q5of>Q7Jf:Q!'/T&!x?'!$>2$2@f;!uU2p+01Bf8!uX250!uX%O!uXEnp!/+W%2<f8!u[FO!u[%<f8!u[-!ta4Cf9!ta31!ta%!%@8Eop!-]K%2=f9!taF!%@;$2=f9!ta+!ywX52!,eN$D!wU'qfBQ7Jf>Q!''/&!wU'QO!&PH21Ef;!uh33O1O!#]mD52p!-Wv%2@f<!ueE!t324O1O!#^&$2@f<!uw,!t653p!%q%%2Af=!t6T5!t6,Af=!t6&!w,Y6!w,%H!w,'sfFQ7JfBQ!'$f&!w,'R!w,%!u=15p!%`L%2Cf?!u=T8!u=,Df@!u='!sdK9!sd,EfA!sd$!uyY:!uy%L!uy'ufJQ7JfFQ!&{M&!uy'S!~W$!tkH;!tk,GfC!tk%!&hW$5MQ1!&hHX5>!tw%P!tw'vfNf0fJQ!&uc&!tv'TO7i3B1bpB013Bg0335S8U!te$p!%xB%2IfE!u&3=!~s%V!~35!%6_$2:p!#98$!-^s$\f9O<Q1J!%uJ%E!'4q1!sW$O!'4t$!'-y'1X!&0I%!,v1$8!%1v$D!s>$O2S8X!sv$qQ1CQ1`O1Q!-\U&2K!&=D$Q2JQ1uf2O2S8Y!&1r'62Q6Of2O1O1O2Q3SO2S8Z!te&Jf4f3!0GW,000S8[!'Eg%3C2cspB113C!s+$6Q2?p!+k[&?fFO1!sO%!#E5/!s}$F!ud6;!ud&S8\!ug/F!ug/]!ug,FO2S8^!ug;L!ug&8YQ!uB+K!uB7_!%`=+!u<2J!u<%G!u<1!z9Y?!z9%Q!z9&!#B64p!&nR'p!/I$+p!&nU2!/`0Y!#Da%OOfOQ5MfKQ36fG!{X/`!#E`$!vD$H!wa6=!zG6I!w^/a!w^,IO2S8b!w^;O!w^6N!w^7c!w^<M!w^%J!w^2!tg+J!tg/d!tg,JO2S8e!tg;P!tg6O!tg7f!tg<N!tg%K!tg/!yEY!%x:$1U!yE@!&tv3p!/Fo&!&tymfSQ5MfOQ36fK!yH/g!#CK$!w7$L!w7/h!w7,MO2S8i!w7;S!w76R!w77j!w7<Q!w7%N!w70!tM+NO2S8k!tM;T!tM6S!tM7l!tM<R!tM%O!tM,!x\Y!/YW%Y!x\@T!xa,!x\,H!xa7!x_X!#Ph%OOfWQ5MfSQ36fO!x_/m!x_%!vx$PO2S8n!vx;W!vx6V!vx7o!vx<U!vx%R!vx-!t;:X!&Q=%8p!t>0W!t>7q!t><V!t>%S!t>'!x6YK!x6%]!x6@X!x;,!x6,L!x;:!x9X!#U}%OOf[Q5MfWQ!0/^0S8!#eT%!vl6Z!x%6Y!vi7s!vi<Y!vi%V!vi'g034VS8tp+05Np+01`fVf^fZp!-Sd&Wp!&;S>!'0z/+02K!&7V-p+01kO2O1S8uf=fJp+04Fp,!&E9+5!vw$`!&Eq&2!'C1%!&Eq%1np+04B!#H[&!sR&!sM0oQ1sQ1kQ2bO1fF!&$d1f0Q1[!#c9%k!-ow~!-ow=Q4v!&R:1!&_gB2JQ4w!&q1$112[Q!-nxg!%yA&8v!t1$c!vR+0!'$y$!&HO'GS8wO<O;p,8rd_!#L{/!wF0!wA'tfFp+053O:!'ou$!&=lE5NO1Q8u!/7}i8xp+01e!xM~!xMAE!xMTf0!xL-!&dVfS8yQ4fQ5~!0pFQ!s%~!s%r2=O1!s$~!s$VS8zQ5~!&,f%1u!&|_'Q3S!#3x%JS8{Q69!sI/Q8zO1S8|O2S8}!s<&5{O2S8~O!&XR%Q!s1$!&qy?8}Q34!&qyb!&p8&Q8|Q33!&qqQ8zQ33!&q@&3O2O<OBQ8~Q8!'#e&8~O2S90O<!}M~!}M@!&o_$!&pn+|O3S91!#7&N6e!&oe$!wf$92!}gp!#U?$8}!yC$eS93Q6OQ8xO1g0367S94!#6B~!#6B4O6O5f1!'2P'21!#6K~!#6KD6a!#6KOQ6e!wcp!#Yz$Q28!wa$5!#6X%!'5F+!~/&28!~R7!~O,34!'59%6UO1S96O1S97O2S98Q!~L'!sL&:Q1L!&v\$99O2S9:!~bF98Q9:!~bc34!s%$!}}%4O2Q97Q99!~jR96!sZ&!'2q?6FQ6GQ6UQ6U!&~v&U!'2Y'!#3@$90O<Q!'2?$6UO!'2?0!v<%!&Ob$q!t>$U!'2B,6U!'%S$9<!sG,!'2E'99Q!'2Ec!'2H<!'23+!&B#:!&nQ:!&pu9M!&ocDsQ6b!&}g,!'GaU6bQ!/Q#/74!&pT/!&E%E6aQ59!&E%$!#6U'!&C<L32i3D4__p!$3t$D!w%1EQ1Jf!'7X%f1!xY-9<!-oA+!'$+$1!&o>$2O2!s4%!'HJ$!#Lj+!'4Y0!s+$D!#}i$1qf!'8Z$Q9;f;Q1uf<!&oJ/!'4^SpB2133!s+$!'4E'!z[$5!#84$Q6PQ6QO6S9=!#6l$!'3;%20!#6l~!#6lEc!#6lQf!#6lw;O2eS9>!#6>%6Y!#5{'6^!#5eE!'4D%`!#3Q-!#?`~!#?`>d!{{0!#?RHgQ!#?Hw6i!z:&2!'/b'j!#:M%eS9?O!'Xh%oO1fNOOi3E3Hp!}W%Ei3F6Hcells!s6$F!&tu,00!&tu%00!&_0'hi3G3MI6!sS$G!sSEH4STK!sT%H!sT+1!sT;I3FR!sS%I!sS'1!sS62136Q7Jg037JQ4{!'WX~!'WXc!'>Q+?!/%t3!s%-!'>U$!#KI99@O2S9A!z$&S9B!tMA9A!/apS!t0%CQ1KQ9@!-wY%f!/a{p{O!/a{${!/j1&!w}N3aQ9@Q1OO2Q9CQ3m!sz&3d!s='S9DO2S9E!#^[-Q6q!s\+!'37'1O!'37$9FO!'37&9@Q1YQ6uQ1OQ6v!sx,GO2Q9D!'3,+Q6y!sC%Q6zQ3je!'j|$9E!vS$D!/wA&6NQ6}!sk,HeQ9HQ6rQ6xQ6{Q6|Q!'2l09!'1a/71f:!'2[3>!sI12f?!'2O3C!sI13fD!'2C8!s%/!/3T$38^S9I!&_6$g039J!s-%:3!sJ$!0r}%!/3@'gO2O3Q5BO3Q!s['!sA'i!sL,h!sL%>Q5CQ5!'y\%!&`'B!}+%f2!s<84!&`K%7O2O4f7!&`M+!&`O$!sX-!s^13!s^&6!s^3f7!&aK/5O2!s|1!&aHD!s=9g03:TS9J!#39U!'ce$bO2S9KQ4s!#C;+O6!#C6I!/??'@O1O2S9L!sm$r!x?%;8S9MQ1qQ9K!sP-?Q6!/6t$2O3!/?e,!sg&N!&`<,!&a}C!'8\O9O6!#@ADCQ4I!#4q+!tNC!s=9!wQXI!wFX9A!w6+Q!w1%4I!vr,6!,Be&4E!vtO!uL:B!&gS`!#:=$!v{'!sr,LO8!tbF!#K}?!/=9$!y`+5!y`%O!t94!t&V9N!w^0!sraO!&hr+9LQ59!&kMh!/>/%9!sr4!{RC!z-/8!s$1!'>TQ?i3J4__x5!s4$Ji3K4__x!#B3$Ki3L4__x7!s4$L!s+$2!#8p;6tg00P?S9P!#;F%!#Md$4!#;t%3bf7!&jz$!#;g'1Jf8!/;9%!#;S$9FQ!sd1!#<[-f8!'?a$!se+!#=q,!1Vp+!#xV&JQ5Ef6O!#P=&!#UO$Q2Jf8Q4nf9!'&l%!&lT$8!sM+8!sM$!sp/!s+J!&la7!s+$J!s+$K!s+$L!#P~$f0Q9EQ6wQ9GQ3e!&ld+!&m50Q9Df<f>f?f@!&m#'4HspE!/AS1@!#BU,c!#B'+!'A`%b!#BI+!s8&!#Ql,37!w,'D!uo$ei3M2H!#Q]$Mi3N2H!#Qo$Ni3O2H2!s2$O!s+$8p!'AqW!s\$!'1t&3dQ4{!#BN$!tK$O3S9QO6!#}ZX=O6S9Rp+01O!#}]?Jp!/vw&!&:u&!'q\,fefa!#}QW!$XZ%OOfMQ7JfIQ36f!0[~,S9SO7ei3P2_H!|T$Pi3Q3Hk!|u%Q!#M,DR4Hfr!sT%R!sTES5Henv!sU%S!#M/>!sU%T4Hfc!sT%T!#N2Bf|f0O!/3V$h!t$EU2m!s~%U!s~712G!sR-V3!tS'V!sSEW2F!sR%W!sREX2!v%&X!sREY2v!#5_$Y!sREZ2v!&yS$Z!sRE[2v3!sR$[!sRE\2c!#6o$\!sRE]2!vR&]!sRE^2c!uR%^!sRE_2c!uR%_!sRE`2c!uR%`!sREa2c!#K<$a!sREb2c!'n6$b!sREc2c!s2$3c!sREd2v!tR%d!sREe2v!tR%e!sREf2v!tR%f!sR=i3g5Hpost!sO$g!sa$Qi3h3s6!&tP$hi3i1u!s1$iO:i3j2FCpB213j!s:$;!s+$<!s+$=!s+$>!sj$!/zO0B012Vi3k2po!sJ$k!0>-7p!'K@$!'C/-!0-~63Rp+03Q!'?v%T!/|=A!'C72VO!'Kr&jO!'C+&b!'C+JWO1Q4[!'Bu~!'Bu-X!uQ0!'Bs4Wfd!'L@&!u{?p,5FREE0!$P'$3ZO1O1Q!'BZHQ7>Q!'BP9!sr'!#;UF!tl/6S9T!'&$7!tk+!'%u$!s5$[O1!'?j%!'AjW!#p{%U!'Aem7AO@Q!'A709T!wI%!',v~!',v>Yff!$Fu%!vt;[!vt1\!vt'!'@X$!'PMV4[O2S9Vp!'PL~!'PL<f!tzJ!to~!tm$!tj$ff!wO+!wM$f!'?F&9U!#I<%;Q9VQ9UO3eQ7HQ!'4J$;!'4J~!'4JL\fi!yRB^!yR1_!yR-!'44~!'44t!'2GA:p+04!sA$!$h$A3ofDf|!$z|F!sz+O3f|f!%=QP!s-&!&MVe!s-$!'2-R7D!'1^~!'1^q!'1QA!wL$3!xHF41fF!'7[1!xH@3!xH$~!xH~!xHa!wr~!wrB!w{G!'/d@!w#$4!w{G!'k$$1@!w~M4O!%Uc%@!x%~!x%_!#VoW3d!'/]~!'/]j!',}A!wf$6!xeG4!',o$B!xeM6!xe'!'5D~!'5DX!wp~!wp]!'+>@!vq$7!wpG5!'+0$C!wpM7!wp'C!wp~!wpW!}OYh!'+7~!'+7a!'&WA!wU$9!xTG7!'&I$E!xTM9!xT'!'1e~!'1eP!w_~!w_T!'$p@!v`$:!w_G8!'$b$F!w_M:!w_'F!w_~!w_O!},Yl!'$i~!'$iX!'#1A!wD$<!xCG:!&~{$H!xCM<!xC'!'--~!'--H!wN~!wNK!&}J@!vO$=!wNG;!&}<$I!wNM=!wN'I!wN~!wNG!%CtX0!&}C~!&}CO!&{cA!w3$?!x2G=!&{U$K!x2M?!x2'!'&O~!'&O@!w=~!w=B!&y|@!v>$@!w=G>!&yn$L!w=M@!w='L!w=~!w=?!|AY4!&yu~!&yuF!&x=A!vz$B!wyG@!&x/$N!wyMB!wy'!&~p~!&~p8!w+~!w+9!&vV@!v,$C!w+GA!&vH$O!w+MC!w+'O!w+~!w+7!{wY8!&vO~!&vO=!&toA!vi$E!whGC!&ta$Q!whME!wh'!&{9~!&{90!vs~!vs0!&s0@!ut$F!vsGD!&rz$R!vsMF!vs'R!vs~!vs/!{UY<!&s%~!&s%4!&qIA!vX$H!wWGF!&q;$T!wWMH!wW'!&wZ~!&wZ$!vb~1JQ!&obA!uc$I!vbGG!&oT$U!vbMI!vb'U!vb~0!&o[[@!&o[~!&o['!&m{A!vG$K!wFGI!&mm$W!wFMK!wF'!&s{|!vQy!&l<@!uR$L!vQGJ!&l-$X!vQML!vQ'X!vQz!ziYD!&l5~!&jUA!v6$N!w5GL!&jG$Z!w5MN!w5'!&pDt!v@p!&hn@!uA$O!v@GM!&h`$[!v@MO!v@'[!v@r!zGYH!&hgu!&g/A!u}$Q!v|GO!&fy$]!v|MQ!v|'!&lel!v/g!&eH@!u0$R!v/GP!&e:$^!v/MR!v/'^!v/j!y}YL!&eAl!&caA!ul$T!vkGR!&cS$`!vkMT!vk'!&i-d!uv^!&az@!tw$U!uvGS!&al$a!uvMU!uv'a!uvb!y[YP!&asc!&`;A!u[$W!vZGU!&`,$c!vZMW!vZ'!&eO\!ueU!&^T@!tf$X!ueGV!&^F$d!ueMX!ue'd!ueZ!y9YT!&^MZ!&\mA!uJ$Z!vIGX!&\_$f!vIMZ!vI'!&apT!uTL!&[-@!tU$[!uTGY!&Zx$g!uTM[!uT'g!uTR!xoYX!&[#Q!&YGA!u9$]!v8G[!&Y9$i!v8M]!v8'!&^9L!uCC!&Xr@!tD$^!uCG\!&Xd$j!uCM^!uC'j!uCJ!xMY\!&XkH!&W3A!u$$`!v#G^!&V}$l!v#M`!v#'!&[lD!u2:>!u2;t!u2+a!u2G_!&VP$m!u2Ma!u2'm!u2B!x'Y`!&VW?!&TwA!to$c!unGafvp!&Y@J!s}+!un%!&YG<!ty1!&TJ@!sz$d!tyGb!&T<$0!tyMd!ty&20!ty:!waYd!&TC6!&RcA!t^$f!u]Gd!&RU$2!u]Mf!u]'!&Vz4!th$!&P|@!si$g!thGe!&Pn$3!&PnF!s}+!th%3!&Pugh!&Pu0!&O='!&MgD!t\$k!u[Gi!&MY$7!&MYF!s}+!u[%7!&M`09W!u^[lO6S9Xp!&M`V!t`$j!u_Gh!&MR$6!&MRF!s}+!u_%6!&MY<9W!ui2!u>,Q!&M=E!t6$n!u5Glp!&M/&:!&M/F!t$+!u8%:!&M6E!sX$o!tZGmp!&M$&;!&M$F!t$+!tZ%;!&M/c0!&M/,!&Lk;:p!&OL$!uED50p!&L`&>!&L`G!t$$2!uE'>!&LU@1p!&LU&?!&LUG!t'$3!t''?!&LJa4!&LJ,!&L-83p!&L-&A!&L-G!tn$!$VP&2B!&K{F!sY$!$R9&2C!&Kp_8!&Kp,!&KT@!tD$!$N%&2E!&KIk<!&KI,8T!,4/$3BQ!&J|$9p!&J|&GfE!tR&;O1!tl:;!tl'8p!#6M$!&Ju$Z!&JuD8O!&CT-!&Jc$!&JY<!%YI$4Q!&Il&p!&2R4G!&IfW9!tU1]!s+$!&IG;J!tU'!&I#<H!&I#F!%8k$Q!wG$!&Fu3!&K@&!&FN$!&FD<M!t['!&E|<K!&E|;!&Ej$!&E`<N!t''!&E@<L!&E@kA!&E@,!&C[%!&CI$!&C?<Q!tn'!&Bw<O!&Bw9!&Bm<R!s{'!&BM<P!&BMiE!&BM,!&@e%!&@[<U!tf'!&@;<S!&@;KV!ss'!&?p<T!&?pgI!&?p,!&>,48pQ!&=W=W!&=W1Q!&=R$!&7D$!&=R_IQ4[!&==&Dp,!&==,Jp!&==/X!&==0lp+04@!#9j&!sR&!sM0o!&==08vQ!&9\;!se0!s`'!&9\%1!&9\NL!%4DmS9Yp+01eQ!&6h'8zQ8{Q!&+$$9YO1Q!&'{F!tao!&'{11oQ95Q!%tJ11nQ9>Q!%m?+m!%m?$pB013E!s+$!%m-C!sL$G!sLH!%lwC!sL$!%lpFQ!%J~\;!|h%OQ2}Q9SO7e!tC$P!s+$Q!u=HR!sLHS!ucH!%Hvo!sx$!%HpC!sL$V!sLHW!sLHX!sLHY!sLHZ!sLH[!sLH\!sLH]!sLH^!sLH_!sLH`!sLHa!sLHb!sLHc!sLHd!sLHe!sLHf!sLA!%GX&!s2$!sX%iO:!%GFX!2Mn73=p+03;p+039p!,SN&df;f:f6O8i3l3Kin!t>$li3m5Hfr0!,sW$mi3n3PM!s3%ni3o3ZZ!s3%oi3p3ZS!s3%pi3q4Hfr!%Js$q!u&%!uj+!~v62136!s+$<!#<L$J!1ub$3=i3r3MI!sn%ri3s3WM!s3%s!su?012hi3t3MU!sS%t!sSC!vh%!sL'1!sy<u4STK!sz%u!x27!sT1v3FR!sS%vi3w2j!s2%w!y9C!t#Ex3H!2<M$3x!sSCft!#5xP2C!tmCi3y2u!%T=$y!sREz2u!%T=$z!sRE{2u!%T=${!sRE|2u!%T=$|!sRE}2b!#Q@$}!sRE~2b!uR%~!sRD402b!uR$40!sRE12b!uR$41!sRE22b!uR$42!sRE32b2!sR$3!sRE42b!zA$44!sRC!ux$!uLF52u!tL%5!sRE62u!tL%6!sRE72u!s2$47!sR=i483Hat!sM$8!s_$}O:i492MIpB2149i4:3STK!s3$:p!%fA'!s2%!s+%3>!s>$i!s+$fi4;4HA6!wB%;i4<3HA!tU%<!tU+!#4k9i4=3Ezn!sS$=i4>3Hfd!s3$>!s`?!uc%?5Hwan!u?%?!sUE@4Ea!2YZ$4@!v<7!sT1A4Ehow!sT$A!sT?!u;%B3Lc!sS%Bi4C5Lcsep!s5$!~t+!%d4;4D6Labove!sV$D!sVEE5Lmono!sU$E!sUEF6Ltrans!sV$F!sVEG5Lrefl!sU$G!sUEH4Lloc!sT$H!sTEI4Lpo!v8%I!sTEJ5Lpus!|c$4J!sUEK4Low!xO%K!sTEL5Lperm!sU$L!sUEM4L!xB'M!sTEN4Lstk!sT$N!sTEO3Lmi!sS$O!sS=i4P1L!}8$Pi4Q3Hf!w;%Qi4R2PM!s2$Ri4S2ZZ!s2$Si4T2ZS!s2$!#@g$Si4U3Hr!|m%Ui4V3Hfr!s3$!2hx$Ti4W2FR!s8$W!s8$!#AA$!2xi-~!s+$!z:$2!v'$2q!s+$!4#'$!yz$2!2^v$u!s+$!4K&$!|$$2x!s+$y!s+$!2[p${!s+$|i4X2!uD&Xi4Y1F!s1$Y!sC$!-\Z$!#<v$!/<Z$go").
Qed.

(* ------------------------------------------------------------------------- *)
(* size = 0, both buffers allocated                                          *)
(* ------------------------------------------------------------------------- *)

(** inflateInit2 failed: the handle gets size 0 back, its buffers freed. *)
Lemma pl_ok_g0 : forall i o inb outb, gz_ok (set_size 0 (pl_gb g i o inb outb)).
Proof. intros i o inb outb. exact (pl_gen_ok_g0 g i o inb outb pl_gok Hsz0). Qed.

Lemma pl_er_g0 : forall i o inb outb, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some (set_size 0 (pl_gb g i o inb outb))).
Proof. intros i o inb outb Hob. exact (pl_gen_er_g0 g i o inb outb Hob Her Hmode Hsz0 Hhave). Qed.

Lemma pl_rel_g0 : forall i o inb outb m pin pout j',
  rw_cells usegs m A (hd 0 pin pout) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] -> pl_pm m ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A (set_size 0 (pl_gb g i o inb outb)).
Proof.
  intros i o inb outb m pin pout j' GH ZS ZZ [Hp Hm].
  destruct pl_er_parts as (_ & _ & _ & _ & Ezn).
  exact (pl_gen_rel_g0 g i o inb outb m A nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
           pin pout j' Hsz0 Ezn Hfields Hdisj Hrng Hp Hm GH ZS ZZ).
Qed.

Ltac pl_cells Hc H :=
  apply Hc; [exact H| try unfold GZ_OFF_STRM; try unfold ZSTREAM_PUB; lia|
             first [rewrite gz_head_size| rewrite zs_head_size| cbn [cells_size csize]];
             try unfold GZ_OFF_STRM; try unfold ZSTREAM_PUB; try unfold GZ_STATE_SIZE; lia].

(** The inflateInit2-failure arm: free(out), free(in), size = 0, gz_error, -1. *)
Lemma pl_init_fail : forall (pi po : ptr) (inb outb : list Z) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j j' : list byte),
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 (Some pi) (Some po)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] ->
  pl_pm m -> Forall (fun c => 0 <= c < 256) outb -> frm0 fc ->
  implM usegs (gfree gops (Some po)) s (fun _ s6 ms6 =>
      implM usegs (gfree gops (Some pi)) s6 (fun _ s7 ms7 =>
        implM usegs (gz_error gops (set_size 0 (pl_gb g pi po inb outb)) Z_MEM_ERROR (Some msg_out_of_memory)) s7
          (fun g' s' ms' => evt usegs (Q (g', -1) s') ms') ms7) ms6)
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz (-4)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom usegs)).
Proof.
  intros pi po inb outb s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j j' FR Henv Hfr Hrd GH ZS ZZ PM Hob Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  (* free(out) *)
  eapply implM_evt.
  { eapply glk_init_fail_to_free_out with (A := A) (lo := lo) (r := -4) (pin := addr pi) (pout := addr po) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & Ha0 & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (ZZ1 : rw_cells usegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  pose proof (FREE [] ((pi, g_want g) :: own (Some g)) po (g_want g * 2)) as FC. unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact Henv1| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc]. }
  intros u st6 ms6 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F6 & fc6 & m6 &
                     -> & Hfc6 & Henv6 & Hfr6 & Hk6 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_IOUT; lia).
  destruct (pl_after_call s st6 m1 m6 _ _ j1 FR1 Hfr6 Hk6 (fun iv H => pl_sub_O1 (Some pi) iv H) Henv6)
    as (FR6 & STK6 & MI6 & Hc6 & Hpm6).
  assert (GH6 : rw_cells usegs m6 A (hd (g_want g) (addr pi) (addr po))) by pl_cells Hc6 GH1.
  assert (ZS6 : rw_cells usegs m6 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)) by pl_cells Hc6 ZS1.
  assert (ZZ6 : rw_cells usegs m6 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']) by pl_cells Hc6 ZZ1.
  pose proof (Hpm6 PM1) as PM6.
  pose proof (rd_frame c s st6 m1 m6 _ [] (g_fd g) Hfr6 Hrd) as Hrd6.
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)
                (Lmono c s st6 m1 m6 sp (wz (bv_unsigned sp + -32)) [] [] Hfr6 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr06.
  (* free(in) *)
  eapply implM_evt.
  { eapply glk_init_fail_to_free_in with (A := A) (lo := lo) (pin := addr pi) (pout := addr po) (j := j1)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR6 | exact STK6 | exact (pl_hd_of _ _ _ _ GH6) | exact MI6 | lia]. }
  intros ms2 Hat. unfold glk_at in Hat.
  destruct Hat as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 &
                   -> & Hd0 & [j2 FR2] & STK2 & GH2 & MU2 & WM2 & MI2).
  apply pl_hd_to in GH2.
  subst d0.
  destruct (pl_own_step st6 m6 m2 _ _ Henv6 MU2 WM2 MI2 (pl_sub_nil _)) as [Henv2 Hfr2].
  assert (ZS2 : rw_cells usegs m2 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS6| exact MU2| exact WM2| exact I]. }
  assert (ZZ2 : rw_cells usegs m2 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']).
  { eapply rw_cells_transport; [exact ZZ6| exact MU2| exact WM2| exact I]. }
  assert (PM2 : pl_pm m2).
  { eapply pl_pm_munch; [exact PM6| exact MU2| exact WM2|]. apply Forall_forall. intros iv _. exact I. }
  pose proof (FREE [] (own (Some g)) pi (g_want g)) as FC2. unfold call_contract in FC2.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC2; [exact Henv2| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc6]. }
  intros u' st7 ms7 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (x0 & x1 & x2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & x3 & x4 & x5 & x6 & F7 & fc7 & m7 &
                     -> & Hfc7 & Henv7 & Hfr7 & Hk7 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_IIN; lia).
  destruct (pl_after_call st6 st7 m2 m7 _ _ j2 FR2 Hfr7 Hk7 (fun iv H => H) Henv7) as (FR7 & STK7 & MI7 & Hc7 & Hpm7).
  assert (GH7 : rw_cells usegs m7 A (hd (g_want g) (addr pi) (addr po))) by pl_cells Hc7 GH2.
  assert (ZS7 : rw_cells usegs m7 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)) by pl_cells Hc7 ZS2.
  assert (ZZ7 : rw_cells usegs m7 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']) by pl_cells Hc7 ZZ2.
  pose proof (Hpm7 PM2) as PM7.
  pose proof (rd_frame c st6 st7 m2 m7 _ [] (g_fd g) Hfr7 Hrd6) as Hrd7.
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr06 Hfr2)
                (Lmono c st6 st7 m2 m7 sp (wz (bv_unsigned sp + -32)) [] [] Hfr7 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr07.
  (* size = 0, gz_error *)
  eapply implM_evt.
  { eapply glk_init_fail_to_error with (A := A) (lo := lo) (pin := addr pi) (pout := addr po) (j := j2)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR7 | exact STK7 | exact (pl_hd_of _ _ _ _ GH7) | exact MI7 | lia]. }
  intros ms3 Hat. unfold glk_at in Hat.
  destruct Hat as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & m3 &
                   -> & (Hf0 & Hf1 & Hf2) & [j3 FR3] & STK3 & GH3 & MU3 & WM3 & MI3).
  apply pl_hd_to in GH3.
  subst f0 f1 f2.
  destruct (pl_own_step st7 m7 m3 _ _ Henv7 MU3 WM3 MI3
              (pl_sub_sb _ GZ_OFF_STRM (in_gzfp_self addr dblocks iblocks g) ltac:(unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia)))
    as [Henv3 Hfr3].
  assert (ZS3 : rw_cells usegs m3 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS7| exact MU3| exact WM3|]. rewrite zs_head_size. cbn [disjoint_from].
    split; [lia| exact I]. }
  assert (ZZ3 : rw_cells usegs m3 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']).
  { eapply rw_cells_transport; [exact ZZ7| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
    unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I]. }
  assert (PM3 : pl_pm m3).
  { eapply pl_pm_munch; [exact PM7| exact MU3| exact WM3|]. eapply Forall_impl; [|exact pl_owned_out].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *.
    split; [lia| exact I]. }
  assert (E0 : s_z (g_strm (set_size 0 (pl_gb g pi po inb outb))) = ZNone) by exact Ezn.
  pose proof (Lperm _ _ _ _ _ _ _ _
                (perm_trans (pl_perm_allocs g Hsz0 Ezn)
                            (Permutation_sym (pl_perm_allocs (set_size 0 (pl_gb g pi po inb outb)) eq_refl E0)))
                Henv3) as Henv3'.
  eapply pl_err_call; [exact FR3| exact Henv3'| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr07 Hfr3)|
                       exact (pl_rel_g0 pi po inb outb m3 (addr pi) (addr po) j' GH3 ZS3 ZZ3 PM3)| reflexivity|
                       exact (pl_ok_g0 pi po inb outb)| exact Hmode| exact (pl_er_g0 pi po inb outb Hob)| exact Hhave|
                       reflexivity| | exact (same_pos_refl g)| exact Hfc7].
  intros g1 E _. injection E as <-. exact Hrd7.
Qed.

(** Both buffers and the inflate state allocated: the handle gz_avail gets. *)
Lemma pl_perm_g1 : forall pi po inb outb i, zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  Permutation (pl_O2 (Some pi) (Some po) ++ iblocks i)
              (gz_allocs dblocks iblocks (set_z (ZInf i) (pl_gb g pi po inb outb))).
Proof.
  intros pi po inb outb i Hi Ho. destruct pl_er_parts as (_ & _ & Hw & _ & Ezn).
  unfold pl_O2, pl_O1, owned, gz_allocs, gz_owned, z_allocs, buf_allocs, pl_gb.
  cbn [g_size g_in g_out b_ptr b_data g_strm s_z g_self g_path g_msg set_z set_src set_ain set_size set_out set_in
       set_strm].
  rewrite Hsz0, Ezn. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite Hi, Ho, app_nil_r.
  eapply perm_trans; [apply perm_swap|]. eapply perm_trans; [apply perm_skip; apply perm_swap|]. apply perm_swap.
Qed.

Lemma pl_ok_g1 : forall pi po inb outb i, zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  gz_ok (set_z (ZInf i) (pl_gb g pi po inb outb)).
Proof.
  intros pi po inb outb i Hi Ho. destruct pl_er_parts as (_ & _ & Hw & _ & _).
  exact (pl_gen_ok_g1 g pi po inb outb i pl_gok Hsz0 Hmode Hw Hi Ho).
Qed.

Lemma pl_er_g1 : forall pi po inb outb i, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some (set_z (ZInf i) (pl_gb g pi po inb outb))).
Proof. intros pi po inb outb i Hob. exact (pl_gen_er_g1 g pi po inb outb i Hob Her Hmode Hhave). Qed.

Lemma pl_rel_g1 : forall pi po bsi bso i m p1' p2',
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells usegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) i -> i_tin i = 0 -> i_tout i = 0 ->
  pl_pm m -> pl_blk m pi (g_want g) bsi -> pl_blk m po (g_want g * 2) bso ->
  ivs_disjoint (gz_fp addr dblocks iblocks
                  (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
    (gz_fp addr dblocks iblocks
       (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A
    (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
Proof.
  intros pi po bsi bso i m p1' p2' Hli Hlo GH ZS Hz Hti Hto [Hp Hm] Bi Bo Hd Hr.
  exact (pl_gen_rel_g1 g pi po bsi bso i m A nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
           Hsz0 Hmode Hhave Hfields Hli Hlo GH ZS Hz Hti Hto Hp Hm Bi Bo Hd Hr).
Qed.

(** inflateInit2 succeeded: to the direct / junk test with the new handle ([pl_tst]). *)
Lemma pl_init_ok : forall (pi po : ptr) (bsi bso : list byte) (i : IS) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j p1' p2' : list byte),
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 (Some pi) (Some po) ++ iblocks i) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) i -> i_tin i = 0 -> i_tout i = 0 ->
  pl_pm m -> pl_blk m pi (g_want g) bsi -> pl_blk m po (g_want g * 2) bso ->
  ivs_disjoint (fp_of addr (pl_O2 (Some pi) (Some po) ++ iblocks i)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (pl_O2 (Some pi) (Some po) ++ iblocks i)) ->
  frm0 fc ->
  implM usegs (gz_look gops gfuel
                 (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) s Q
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom usegs)).
Proof.
  intros pi po bsi bso i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j p1' p2' Hli Hlo FR Henv Hfr Hrd GH ZS Hz
         Hti Hto PM Bi Bo Hd Hr Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_after_init_ok with (A := A) (lo := lo) (j := j); first [exact FR | exact STK | exact MI | lia]. }
  intros ms1 Hat. unfold glk_tst in Hat.
  destruct Hat as (ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  set (g1 := set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
  assert (Hli' : zlen (map (fun b => bv_unsigned b) bsi) = g_want g) by (unfold zlen; rewrite length_map; exact Hli).
  assert (Hlo' : zlen (map (fun b => bv_unsigned b) bso) = g_want g * 2) by (unfold zlen; rewrite length_map; exact Hlo).
  pose proof (pl_perm_g1 pi po _ _ i Hli' Hlo') as P1.
  pose proof (Lperm _ _ _ _ _ _ _ _ P1 Henv1) as Henv1'.
  assert (GH1 : rw_cells usegs m1 A (hd (g_want g) (addr pi) (addr po))).
  { eapply rw_cells_transport; [exact GH| exact MU1| exact WM1| exact I]. }
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2')).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (Hz1 : zri m1 (A + GZ_OFF_STRM) i).
  { eapply zri_frame; [exact Hz| exact MU1| exact WM1| exact I|]. apply Forall_forall. intros iv _. exact I. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  assert (Bi1 : pl_blk m1 pi (g_want g) bsi).
  { eapply pl_blk_munch; [exact Bi| exact MU1| exact WM1| exact Hli| exact I]. }
  assert (Bo1 : pl_blk m1 po (g_want g * 2) bso).
  { eapply pl_blk_munch; [exact Bo| exact MU1| exact WM1| exact Hlo| exact I]. }
  pose proof (Permutation_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) P1) as P2.
  assert (Hd1 : ivs_disjoint (gz_fp addr dblocks iblocks g1)) by exact (pl_disj_perm _ _ P2 Hd).
  assert (Hr1 : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g1))
    by exact (pl_forall_perm _ _ _ P2 Hr).
  eapply pl_tst; [exact FR1| exact Henv1'| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hmode|
                  exact (pl_er_g1 pi po _ _ i (pl_bytes_range bso))| | unfold g1; cbn; lia| exact (same_pos_refl g)|
                  exact Hfc].
  - split; [split; [reflexivity| exact (pl_rel_g1 pi po bsi bso i m1 p1' p2' Hli Hlo GH1 ZS1 Hz1 Hti Hto PM1 Bi1 Bo1 Hd1 Hr1)]|].
    intros g2 E. injection E as <-. exact (conj (pl_ok_g1 pi po _ _ i Hli' Hlo') (conj HA0 HA63)).
  - intros g2 E _. injection E as <-. exact Hrd.
Qed.

(** Both mallocs succeeded: the model learns the buffers' bytes, gz_look sets up the stream, inflateInit2. *)
Lemma pl_both : forall (pi po : ptr) (bsi bso : list byte) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  0 < addr pi -> addr pi + g_want g < 2 ^ 63 -> 0 < addr po -> addr po + g_want g * 2 < 2 ^ 63 ->
  Forall (fun iv => addr pi + g_want g <= fst iv \/ snd iv <= addr pi) (fp_of addr (own (Some g))) ->
  Forall (fun iv => addr po + g_want g * 2 <= fst iv \/ snd iv <= addr po) (fp_of addr (pl_O1 (Some pi))) ->
  rw_cells usegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 (Some pi) (Some po)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells usegs m A (hd 0 (addr pi) outp) ->
  rw_cells usegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells usegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> pl_blk m pi (g_want g) bsi -> pl_blk m po (g_want g * 2) bso -> frm0 fc ->
  pl_zcont g (Some pi) (Some po) s Q
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz (addr po)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom usegs)).
Proof.
  intros pi po bsi bso s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j Hli Hlo Hpi0 Hpi1 Hpo0 Hpo1 Dpi Dpo
         FR Henv Hfr Hrd GH ZS ZZ PM Bi Bo Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  unfold pl_zcont. cbv beta iota.
  (* the model learns the bytes of both buffers *)
  apply (FRESH pi (g_want g) s _ _ (map (fun b => bv_unsigned b) bsi)).
  { cbn [ms_mem]. rewrite pl_gz_bytes_of. exact (proj2 Bi). }
  { unfold zlen. rewrite length_map. exact Hli. }
  { apply pl_bytes_range. }
  cbv beta.
  apply (FRESH po (g_want g * 2) s _ _ (map (fun b => bv_unsigned b) bso)).
  { cbn [ms_mem]. rewrite pl_gz_bytes_of. exact (proj2 Bo). }
  { unfold zlen. rewrite length_map. exact Hlo. }
  { apply pl_bytes_range. }
  cbv beta.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (pl_split64 m _ jz ZZ) as (zm & zst & za & zf & zo & zr & ZQ).
  replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) in ZQ by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
  (* out, size, zalloc / zfree / opaque, next_in, avail_in: then inflateInit2_ *)
  eapply implM_evt.
  { eapply glk_after_malloc_out with (A := A) (lo := lo) (pin := addr pi) (pout := addr po) (outp := outp) (ni := ni)
      (ai := 0) (zm := zm) (zst := zst) (za := za) (zf := zf) (zo := zo) (zr := zr) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1)
      (ti := ti) (no := no) (ao := ao) (to := to) (zp1 := p1) (zp2 := p2);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact ZS | exact ZQ | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & (Ha0 & Ha1 & Ha2 & Ha3) & [j1 FR1] & STK1 & (GH1 & ZS1 & ZQ1) & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0 b1 b2 b3.
  pose proof (pl_sub_O2 (Some pi) (Some po) _ (in_gzfp_self addr dblocks iblocks g)) as HinA.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_sb _ GZ_STATE_SIZE HinA ltac:(unfold GZ_STATE_SIZE; lia)))
    as [Henv1 Hfr1].
  (* what the state-block writes leave alone *)
  assert (Dpi' : addr pi + g_want g <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { rewrite Forall_forall in Dpi. pose proof (Dpi _ (in_gzfp_self addr dblocks iblocks g)) as H. cbn [fst snd] in H. lia. }
  assert (Dpo' : addr po + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr po).
  { rewrite Forall_forall in Dpo. pose proof (Dpo _ (pl_sub_O1 (Some pi) _ (in_gzfp_self addr dblocks iblocks g))) as H.
    cbn [fst snd] in H. lia. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. eapply Forall_impl; [|exact pl_owned_out].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Bi1 : pl_blk m1 pi (g_want g) bsi).
  { eapply pl_blk_munch; [exact Bi| exact MU1| exact WM1| exact Hli|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Bo1 : pl_blk m1 po (g_want g * 2) bso).
  { eapply pl_blk_munch; [exact Bo| exact MU1| exact WM1| exact Hlo|]. cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1) as Hfr01.
  (* inflateInit2_: it keeps the head, the buffers and what the handle owns *)
  set (Kx := (A, A + GZ_OFF_STRM) :: fp_of addr ((po, g_want g * 2) :: (pi, g_want g) :: gz_owned dblocks iblocks g)).
  assert (HKx : disj_all [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn [fst snd disjoint_from]; split; [left; lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *;
                        split; [lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *;
                        split; [lia| exact I]|].
    eapply Forall_impl; [|exact pl_owned_out]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. split; [lia| exact I]. }
  (* the stream lies in the handle's block, and every kept interval is owned *)
  assert (HOS : owned_in addr (pl_O2 (Some pi) (Some po)) [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
    split; [exact (pl_sub_O2 _ _ _ (in_gzfp_self addr dblocks iblocks g))|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HKO : forall sp', kx_off addr (pl_O2 (Some pi) (Some po)) sp' Kx).
  { intros sp'. unfold kx_off, Kx. apply Forall_cons.
    - left. apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
      split; [exact (pl_sub_O2 _ _ _ (in_gzfp_self addr dblocks iblocks g))|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros [x y] Hxy. left. apply Forall_cons; [| apply Forall_nil]. exists x, y.
      split; [| cbn [fst snd]; lia].
      cbn [fp_of map fst snd] in Hxy. destruct Hxy as [E|[E|Hxy]].
      + rewrite <- E. unfold pl_O2, pl_O1. cbn [fp_of map fst snd]. left. reflexivity.
      + rewrite <- E. unfold pl_O2, pl_O1. cbn [fp_of map fst snd]. right. left. reflexivity.
      + apply pl_sub_O2. rewrite pl_fp_split. right. exact Hxy. }
  pose proof (INIT2 (pl_O2 (Some pi) (Some po)) (A + GZ_OFF_STRM) 0 0 ti no ao to p1 p2 zm zst zr Kx HKx HOS
                    ltac:(pose proof pl_hA; unfold GZ_OFF_STRM; lia)
                    ltac:(pose proof pl_A16; unfold GZ_OFF_STRM; lia))
    as IC.
  unfold call_contract in IC.
  assert (ZP1 : rw_cells usegs m1 (A + GZ_OFF_STRM)
                  (zs_head 0 0 ti no ao to p1 p2 ++ [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr])).
  { apply pl_rw_cells_app; [exact ZS1|]. rewrite zs_head_size.
    replace (A + GZ_OFF_STRM + Z.of_nat (Z.to_nat ZSTREAM_PUB)) with (A + 184) by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
    exact ZQ1. }
  eapply implM_mono.
  { change (wz GI_INFLATEINIT2_) with (wz GZC_INFLATEINIT2_).
    eapply IC; [exact Henv1| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta. split; [exact ZP1|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact (HKO _)]. }
  intros ri st5 ms5 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F5 & fc5 & m5 &
                     -> & Hfc5 & Henv5 & Hfr5 & Hk5 & Hres).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_INIT; lia).
  (* across inflateInit2_ *)
  assert (FR5 : rw_cells usegs m5 (bv_unsigned sp + -32) [CB 8 j1; C8 s1; C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FR1|]. intros x Hx. eapply Labove; [exact Hfr5| rewrite pl_sp'; lia| exact I]. }
  assert (GH5 : rw_cells usegs m5 A (hd (g_want g) (addr pi) (addr po))).
  { eapply pa_keeps_cells; [exact GH1| exact Hk5| left; reflexivity| lia|]. rewrite gz_head_size.
    unfold GZ_OFF_STRM. lia. }
  assert (PM5 : pl_pm m5).
  { eapply pl_pm_keeps; [exact PM1| exact Hk5|]. intros iv Hiv. unfold Kx. right. right. right. exact Hiv. }
  assert (Bi5 : pl_blk m5 pi (g_want g) bsi).
  { eapply pl_blk_keeps; [exact Bi1| exact Hk5| unfold Kx; right; right; left; reflexivity| exact Hli]. }
  assert (Bo5 : pl_blk m5 po (g_want g * 2) bso).
  { eapply pl_blk_keeps; [exact Bo1| exact Hk5| unfold Kx; right; left; reflexivity| exact Hlo]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr01
                (Lmono c s st5 m1 m5 sp (wz (bv_unsigned sp + -32)) [] [] Hfr5 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr05.
  pose proof (rd_frame c s st5 m1 m5 _ [] (g_fd g) Hfr5 Hrd) as Hrd5.
  destruct ri as [i|rc].
  - (* Z_OK: gz_avail *)
    destruct Hres as (Ec0 & Hti & Hto & (p1' & p2' & ZS5) & Hz5 & Hdi & Hri & Hxi). subst c0.
    rewrite pa_gzw_wz.
    eapply pl_init_ok; [exact Hli| exact Hlo| exact FR5| exact Henv5| exact Hfr05| exact Hrd5| exact GH5| exact ZS5|
                        exact Hz5| exact Hti| exact Hto| exact PM5| exact Bi5| exact Bo5| | | exact Hfc5].
    + unfold fp_of. rewrite map_app. apply pl_disj_app; [| exact Hdi| exact Hxi].
      exact (conj Dpo (conj Dpi Hdisj)).
    + unfold fp_of. rewrite map_app. apply Forall_app. split; [| exact Hri].
      apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia|]. exact Hrng.
  - (* Z_MEM_ERROR: free both, gz_error *)
    destruct Hres as (Ec0 & Erc & ZS5 & [j' ZZ5]). subst c0 rc. rewrite pa_gzw_wz.
    eapply pl_init_fail; [exact FR5| exact Henv5| exact Hfr05| exact Hrd5| exact GH5| exact ZS5| exact ZZ5| exact PM5|
                          exact (pl_bytes_range bso)| exact Hfc5].
Qed.

(** size = 0: malloc(want), malloc(want << 1), then [pl_both] or the allocation-failure arm. *)
Lemma pl_z : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  frm0 fc ->
  implM usegs (gz_look gops gfuel g) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None mE (seg_rom usegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_UPLook ()) [] "#=4^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4p'5g00f@S10g00ebS11g00A_S12Q!s%1g00BDS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Ig00fcQ!tA$BiS1;!t8$!t0&<O1Q1:O2S1=Q10Q11Q!t4%>O1S1?g01I>S1@f0O1g01JGg01Kbg00h^S1Ap,2Stp,3ptrp,2Clp,4addrp,3envp,5framep,6clientO8g00?3S1B!sS&2St!tk%CNS1C!tL'5!tf%DO1S1EpB1000S1Fg00:ES1Gg009eS1H!tD%g001XS1IO2S1JO1S1K!uj'I!tS%f6f5f4f3f2f1f0O7S1Lg01M5S1MQ1Af5O2!t0%i202lopB1120i212tp!s2$1i222s!s2%2i231O!s1$3i241m!s1$4i251s!s1$5i261c!s1$6S1NQ!u^1FQ!tk-Q!tU$NBS1O!tU$f1g00ilS1PQ19f3O2S1QO4!ti%!tc%!t]%!tW%!tR%!tM%!tH%!tC'R!tCD0>RS1SQ1H!s7$!vW$TQ1Tg00GhS1Ug00HBS1Vg00@GS1W!sL%f0O3S1Xf2O2Q1VQ!tt%4O2S1Yg00?jS1Z!sO/[O2O2i272ivpB0127g00JSS1\!yA'!y<$f4O3S1]O3!u]U^!u]8!u`,g01OMQ1Jf4f3O3!xx&8f7!x|$!xz$O7!s<&9!s>$!y:&O7S1_!t]+!tc8i282O'!s2$8!to=`!to5!wQ0!tK&!t_-f0O7g01P8S1ag00H^S1b!w^%E_S1c!v}&1Q1QO4Q1]O3f6f5O3g01QES1dQ1Af7f6O3Q!{?%7O2!tQ$!t5$;f:!ut+4O7!}O'!s>$:!ux$6g00K_S1eQ1TO1S1fO7!|$'!s+8!wp8i292m!v9%9!v37g!v3A!v6-!t{%4f3!v6%Q1BQ1V!us%!z?%QQ1YO2S1hO2Q1aQ!vI$Q!vD+2!z`&5O2O4Q!z536O3O3f8f7O3Q!vW%9f8!vW+9O2!tS&=f<!v<$!vV$O7!v+>!v22i2:3sp!v#%:!v?/!v9=i!}n>!v6%!s=+!tl&:!zx/!{4+;!yc&!s>$O7!}c,!x~$!s0$8O2S1jO2Q!#4%$;Q1j!s@&9O2O4!so&>!uu$!yO&!us=i2;2O!um%;i2<2m!s2%<i2=2s!s2%=!v9/!v2:!v+2k!y?8:Q1G!z]&l!xW$!xf40!u?&2O2S1mO4Q1fO3!~b%!xX&5f4!|B$RRS1n!#3;&n!w,'n!sn%!|G19f2f7!zF'Vf0!yl$2pB0120!s-&1!s-&3O2!|j+9f8!}&0!vY6>3lo!y<%>i2?1X!s1$?!v;-!yA8o!v;5:Q1l!tG+4f3!xs$!#3Z%!s{4!su2p!su0!s',!w<'!t,3!}Q2!uf-!s>'!#6\%!s>&:!s@/!u~4!ti+i2@2m!x{%@i2A2m!t{%Ai2B2m!yM%Bi2C2s!sJ%Ci2D2s!sJ%Di2E2s!sJ%E!uM'q!uM5!uE-:Q1lQ1Gg01RlS1rO1!uU25f4!u=%Q1h!#9E$T7S1sf3f0O2Q1sf5f1!#>x+F1x!tE$F!#6W/!}U%6!}S$!xk6G2X!xj%G!u}-!|$/!xk&i2H2s!sP%H!s+$!x$+t!uY@lQ1:!t^+7!#A=-!~u&Q!|;&1O2!uJ%3Q1mO2g001>S1uQ1E!u3$1f7f3O1!#=<,!x-1F!u5-!zt5!u%2v!#@,@I!#8P2!#=,'!#Dr'!vu$5!u=$5Q1S!~]$TQ1UQ1Vg00F?S1w!~O$2Q1[!#8z%Xf4!}h+7!#8\37O3!uR1i2I1n!u#$Ii2J1!yh%J!s+$!#4s-!#4m=x!#>8>!s%'_!uI,:f9!uI,!#5'33Q1w!u{$2!#5#&!#:M%dQ1Af:f9!#:Y':!#>2->f=!zE,!}F->f=!#8%%9!t836Q1wf6!#;|&fO3!#>CA!xq'I!vAF!#4y7yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2S23O2S24O2S25O2S26g01UFS27!w-&AQ1Hg0000!#KU'DSp,2ISO3S28!#Fh$29g03;[g01W`S2:!s`$O1!sW3p,4gopsp,5gfuelp,1gO7S2;p,2sEg01_6S2<Q!#Lk6!#Ld-Q29p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1c!tU$p,2mEp,2loQ1fQ1fQ29g01`JS2=!uE57dblocksp,7i!s0%g00E=S2>Q28Q1Z!s+$If0O3O2O6i2K1r!|;$KS2?g01a\!uc4!vH,!#OU%zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!t^5p,6rd_eofp,1g!s|&g008W!t@51gO4O1S2@OAS2AOOS2Bg01c4S2Cg01d?S2D!w>7fBfAf@!wD,g0115S2EQ19Q2@O2S2Ff?!#A+,9!weW!#4d&OOf4Q!t&$g03<jO2S2Gf3g00_RS2HQ1:O1S2I!x2$g01f^S2JQ1AO1O7O7f0Q1NQ26Q1BQ1RQ25Q!{I-29Q!zF&Q2BQ2CQ!uc:FfEfD!uc,Q2FfC!ux%!u[%!uSX!v7&OOf8Q2Gf7Q!u9&Q!u42!u'$1BQ1^Q24!u4WJfIfH!u41G!uI%!u<%!u4X!up&OOf<Q2Gf;!u4;!u'$1BQ1`Q23!u4WNfMfL!u41K!uI%!u<%!u4X!up&OOf@Q2Gf?!u4;!u'$1BQ1gQ22!u4WRfQfP!u41O!uI%!u<%!u4X!up&OOfDQ2GfC!u4;!u'$1BQ1iQ21!u4WVfUfT!u41S!uI%!u<%!u4X!up&OOfHQ2GfG!u4;!u'$1BQ1kQ20!u4WZfYfX!u41W!uI%!u<%!u4X!up&OOfLQ2GfK!u4;!u'$1BQ1oQ1~!u4W^f]f\!u41[!uI%!u<%!u4X!up&OOfPQ2GfO!u4;!u'$1BQ1pQ1}!u4Wbfaf`!u41_!uI%!u<%!u4X!up&OOfTQ2GfS!u4;!u'$1BQ1qQ1|!u4Wffefd!u41c!uI%!u<%!u4X!up&OOfXQ2GfW!u4;!u'$1BQ1tQ1{!u4Wjfifh!u41g!uI%!u<%!u4X!up&OOf\Q2Gf[!u4;!u'$1BQ1vQ1z!u4Wnfmfl!u41k!uI%!u<%!u4X!up&OOf`Q2Gf_!u4;!u'$1BQ1xQ1y!u4Wrfqfp!u41o!uI%!u<%!u4X!up&OOfdQ2Gfc!u4;xQ1yg01h!#:Q$u!#Sp$iR!#C{8g01j_O3S2K!sT/kk!sN,g006;!sc9S2LO3g003DS2MO3S2N!sk$Bg00?NS2OQ2Mg018i!sd;PO2Q2OQ2Pg00@dS2Qg00AAS2R!#pX,2SQ!s6&;!s%'!s?$O1S2TO1S2UO1S2VO2S2WO2S2XO2S2Y!#cb$!tN%1[!tN;ZO2S2[Q1ug003b!#LK,2g0050!s7,Q!u_&7I!sK/O3S2\O2S2]O2S2^O2S2_O2Q1BQ2KQ2_!yOWwfvfu!yO1tfs!yf%fofn!yOX!z5&OOfiQ2Gfh!yO:!u'%1BQ2NQ2^!u4W{fzfy!u41x!uI%!u<%!u4X!up&OOfmQ2Gfl!u4;!u'$1BQ2YQ2]!u4Vp+01@f~f}!u71|!uL%!u?%!u7X!us&OOfqQ2Gfp!u7;!u-$1BQ2[Q2\!u7ZDp+01Cp+01B!u=0p+01A!uX+!uK%!uCX!v#&OOfuQ2Gft!uC;[Q2\g01m8!uH$OQ2M!#Ow%`Q2OQ1wQ2@g00I>S2aO2S2bQ2QQ!~I&!~C$!~:%cO1S2dO1S2eO2S2fO2S2g!|q&`Q2g!vDZIp+01Hp+01G!vD4!s'$E!vj3!v]+!vSX!w9&OOfzQ2Gfy!vS;`Q2gg03>:!#T_$!uAGLp+01Kp+01J!uA4!u]/!uP7!uAV!v+2f~OOf}Q2Gf|!uJ5p,4Hsz0g01nQS2h!#dG$!u9$O2S2i!xZ$6O1S2jO2S2k!#7V$Q2i!#b?$2MQ2j!s1'g01oBS2lQ2i!s<$S2mO2S2n!#^s-S2og00SJS2p!y`$!yH$q!z:'SO2S2r!t#'e!#9o%MQ2f!#_s&S2s!s/'t!sN'!s\$ug00OcS2vg00T2S2w!t,%f1O3pB0000i2L2HapB012LS2xQ2uQ2v!si'!zr$y!#`f,LS2zQ!tr&VO2S2{Q!tg,V!tg,W!tg,|!s/'}!t&&!tR&V!tR,!tL'~!tL1WO2S3!#b4-LS31f1g00R4S32g00TVS33g00U<!uh'O2Q2reS34O1S35Q2|f4Q!s3%6Q2sp-0Q1IQ1eg00U]S37O1Q1GQ37O1g00VgS38Q1If1O2S39g00WcS3:Q1I!sE$XAS3;g00XeS3<!s;'YPS3=g00YoS3>Q3>g00ZOS3?g00d4S3@Q!sQ&Q3=Q!sG$Q!sB$[SS3A!sB:\7S3BQ1Ig00^oS3CQ1IQ2MO2S3Dg00dXS3Eg00]ES3F!uC$3O2S3GO4g00^OS3HO7S3Ig02X`S3J!t27f3O6O7Q2HQ3>O1Q3IO8g00`4!sR,?O2S3Kg00`Vf0f2Q!w3$aHS3Lg00ahS3MO2Q1uQ!s6$bHf0f2O2Q3MO3dg00c4!u%%f1O3O4S3Ni2M4__ffpB212Mi2N8__varmap!s8$Ni2O5__wit!s5$Oi2P4__x1!y,$Pi2Q4__p!s4%Q!x0'!#7>%f0O2S3Of1!z9'!x&%P!yK-P!s+$Qf0Q2XQ2PfBO3i2R7__arith!t@$Ri2S7__sat67!s7$Si2T!s7&5!s7$Ti2U!s7&4!s7$U!s='V!s=&6!s7$V!se'W!s=&8!s7$Wfs!#e~0Q!#ekHQ2>Q28p,1gO2S3QO6S3R!#6F&tpp,2lop,5HenvEO8!#}T$!t,$!#g,$2iO4fx!tG2!sg@M!sg'O2p,5Hheadg00gOS3S!s@'Q2@g012gS3Tg0145g015C!#Ez93UO1S3Vp,3nxtg016NQ!s9%Wg017!#FX:3XQ2Z!#fp%Q1Z!sL%Q1G!}%':e!s_;YO3O1S3Zg0026!sK;[Q2Pp,3inpp,4outpg01;J!sT;\p,3howp,5startp,3eofp,4pastg01<Z!s_;]g01=!#J[:3^p,3rstp,4skipg01?!#Kl:3_g01@I!sD;`g01AV!sD5!#kL%1gO5S3ag01B!vT8!u@$d0O5S3b!s2%1OHO4g00L?Q1IQ3[!s+$!xl/Q3TQ!xB'Q3WQ!wu$Q3Zf0!vw3Q!v\@Q3]Q!u~2Q3_Q3`Q3aQ!t\0i2X1z!~]$Xf0Q2M!#=2%O6!tgIQ2M!thyS3cO4g023WS3d!#CQ'1!{t&O1g03?RS3eQ!#s^BQ2PO6S3f!}]$!sg-!s\$g01XjS3!#D]/!sI,Q!t,Fg02`<S3hQ2P!#>T$3iO6S3jf1!t:3Q3gg03@`S3kp,1g!#yy$Q2Bf0O6i2Y3ms!#{z$Y!s+$Di2Z2po!s2$Zf0O7i2[3ms!#7P$[!s+$Ei2\2pi!s2$\S3lg024iS3mQ2@!#tY%!#yf/!#4f+S3nQ1fO3S3og03B6S3pg03CIS3q!$4s,:Q1uQ1:f3!#pi$Q2PO2S3r!#?>,!s++i2]2a!#?P$]S3sQ1FQ3Sg028\S3tf0Q2@g029iS3u!y[Ng02;8!}Q;v!yy%g02<F!sJ;!z?N`Q3ag02=US3xQ1Dg00mPS3yQ!s%'g00moS3zO1O1S3{O1S3|O1S3}!~B'3S3~Q!sb$Q3}g02>4!s1$y!s%:}O1S40O1S41O1S42O1S4!#Wc%O1S44!s}+O3S45!{{'JS46O4S47!w0$9S48!#Is7!#Id'p!#I>`,2mEOJ!#K+@Pp+01Op+01Np!#K+2Mp!#KM1!#Mw4!tlW!#Kt2O!tM$BQ2G!u,$!#K54g03D[!{{+!z?9P!yBQQ3wQ3~Q!wa+Q2kQ2oQ2qQ2tQ2xQ2zQ2{Q2}Q2~Q31Q35Q2|Q36Q2s!#GI$Q!#GD-Q39Q!#G0%Q3;!#E'6Q3I!#E$/Q3KQ3N!#Cx$!#Cl$!#Cc$!#C[$S49Q1IQ3OQ!#C20S4:!}B$f=O2!#By$!#B/$!#BL$!#BX-!#BM-!#BB$!uWRI!u]6g00VIS4;!tj$8Q1If2O2S4<f1!s5&3O2S4=O4S4>!v-D!#IV7Q!#IQ&\bS4!#<Q$GQ!#I?%!#am%2S4@O3S4Ag00]hS4B!sF';!sF+CO4Q3HO7S4D!w;+4D!w;Ci2^4__x!#7i$^i2_4__x3!s4$_!v1-VQ1wf0f!t7$E!uw%F!s<&1f2O2!u{%G!#H13^!s+$_f0!#7l%a!{6$4HAloO!#G[$RS4H!x>|!zoU@!{-;!x%?!wv$Eg00e?S4!vO$!#N`%SO2S4JQ11Q2UO1O3!wi&O7S4K!wk,K!|$EL!uE$BQ3OQ2Of0Q2WO!wK$M!s;$PQ2Of1!s;&!|I1Nf0Q2PfF!|IU!#:v2Q!#:[&!#6RO!#6O~!#6O1p!#8Q0g03F4f3!~`XbQ37g02?oS4Og02@[S4P!}Y$2ADS4Q!xP${O2S4RQ!s?$Q!s:&yQ3zO1O2!s6'zO2S4SO3S4TO3g02AmS4UO2!zW'O3S4V!z\+!#3E`!z1'R!$`v1!#m},2!s+,2d!#=L&!s$5S4WO2S4XQ4BQ3G!#3\'Y!#7q+!tlWGQ4Bg0234S4Z!vP$@Q4C!{x+S4[!t,a!us+8O1S4\O2S4]Q4BQ!#5m,^!t0,!txDQ!ts,]!}m,8O8!}aC!#6F$!#6>54Wf0O2S4_Q1Vf1g020VS4`f2f3!~$%a!sK$\f4O2S4bQ1Vf3Q4`f4Q4\!~40!$AJ0!#6d38stack_ofg02BYS4cO1Q2i!#U'%4Hlo0p,5HlenEp,3HslO6S4d!~y%S4e!~|M!#7/~!ycG3EQ!#6h$!#6]%d!|\%f!x\+g!#6^+g!w{C!yR$Of0!#cc$4h!#6M%f!#6K0f0!vh$5Hsp63!#6N&S4i!vSMg02CmS4j!#Co%M!#6a/f0O5f2OuQ3gQ!#L{,3oQ3pQ3qQ3sQ!#G_z!#pn'mEf0O!$WQ1!s/~!s/F!$LF$BQ1uQ3gfA!#IL$!#O@%3pO2S4k!s4&1wQ2ig00jVS4lQ17!#AL$mO2S4n!#wy,?f>f=Q2F!s\-@!#640;!$m2%!#5d&oO2S4!t9$q!$@'&!$B`&!w7W!$R~'OS4rp+01T!uE'qO2S4sp+01SQ2If0Q2JQ3tO1O7O!$%1':f<Q3r!s6$g02EIS4tf!xk$p!y1+!xz%O5S4u!s\$OQ3t!#B_&4mO4S4vQ1BQ4!$cv$aQ3o!xh'!t4%dQ3t!s8-M!se$O2S4wO2!s$'S4xO2S4y!$RN%9O2i2`2t6!s4$`O2i2a2t5!s4$aO2i2b2t4!s4$bO2i2c2t!#E9$cO2i2d2a!#P$$dO2i2e2a!sl%eO2i2f2a!sl%fO2i2g2a!sl%gO2i2h2a!sl%hO2i!t@$!s4$iO2i2j2a!#Vq$j!tp&]O2i2k2t!s4%kO2i2l2t!sJ%lO2i2m2t!#U`$m!#YK:!#Z%%3lf2!$,n$!|-~!|-ZCQ2CQ!yl%VQ!ya%U!ya5!w}/!ww'!wq'!wk'!we'!w_'!wY'!wS'!wM'!wG'!wA'!w;3!w5'!w/'!vQ~!vQYD!#3Y%4kQ!#3-/@!#3-&!~Tsp+01W!wc&V!wc~!wcT!{^E6!{^~!{^I!x&1F!x&:B!x&~1Y!x&&X!x&~!x&N!wR~!wRPG!wR:Cf?!wR}Z!wR&Y!wR~!wRL!|NE:!|N~!|N@!wq1I!wq:EfA!wq}\!wq&[!wq~!wqF!wA~!wAGJ!wA:FfBf>!wA{]!wA&\!wA~!wAD!|+E>!|+~!|+7!w`1L!w`:HfDf@!w`{_!w`&^!w`~!w`>!w0~!w0>M!w0:IfEfA!w0&=!w0s`!w0&_!#Mp==!#Mp$4x!$wn'!wB|!{tEB!{t~!{t-!wa1O!wa:KfGfC!wa&?!wasb!wa&a!wa>?!wa~!wa+!w1~!w15P!w1:LfHfD!w1&@!%8%%!w1lc!w1&b!w1>@!w1~!w1&!{dEF!{d~!wP3R!wP:NfJfF!wP&Bf>!wPqe!wP&d!wP>B!wP~2!vx~!vx+S!vx:OfKfG!vx&Cf?f;!vxof!vx&e!vx>C!vx}!{BEJ!{Bw!w?1U!w?:QfMfI!w?&EfAf=!w?oh!w?&g!w?>E!w?w!vg~V!vg:RfNfJ!vg&F!~|&!vgli!vg&h!vg>F!vgu!zxEN!zxn!w-1X!w-:TfPfL!w-&HfDf@f<!w-mk!w-&j!w->H!w-o!vVuY!vV:UfQfM!vV&I!~I+!vVjl!vV&k!vV>I!vVm!zVER!zVe!vu1[!vu:WfSfO!vu&KfG!#:[%!vujn!vu&m!vu>K!vug!vEl\!vE:XfTfP!vE&L!}n-!vEho!vE&n!vE>L!vEe!z4EV!z4\!vd1^!vd:ZfVfR!vd&NfJ!#9^'!vdg21!vd%20!vd>N!vd_!v4c_!v4:[fWfS!v4&O!};0!v4f2!v4&1!v4>O!v4]!yjEZ!yjS!vS1a!vS:]fYfU!vS&QfM!#8a,!vSf4!vS&3!vS>Q!vSW!u{Zb!u{:^fZfV!u{&R!|`1!u{e5!u{&4!u{>R!u{U!yHE^!yHJ!vB1d!vB:`f\fX!vB&TfP!#7d-!vBe7!vB&6!vB>T!vBO!ujQe!uj:af]fY!uj&U!|,1!ujX5!uj/8!uj&7!uj>U!ujM!x~Eb!x~A!v11g!v1:cf_f[!v1&WfS!#6g-!v1X7!v1/:!v1&9!v1>W!v1G!uYHh!uY:df`f\!uY&X!{R1!uYX8!%eb%!uY$;!uY&:!uY>X!uYE!x\Ef!x\8!ux1j!ux:ffbf^!ux&ZfV!#5j-!uxX:f6!ux,=!ux&<!ux>Z!ux?!uH?k!uH:gfcf_!uH&[!zw1!uHX;!zw$!uH&>!uH&=!uH>[!uH=!x:Ej!x:/!ug1m!ug:ifefa!ug&]fY!#4m-!ugX=f9f5!ug'@!ug&?!ug>]!ug7!u76n!u7:jfffb!u7&^!zD1!u7X!#GF$2!u7%A!u7&@!u7>^!u75!wpEn!wp%!uV-p!uV:lfhfd!uV&`f\!#3p-!uVX!#M^$4OOS4zp+02C!uY&B!uY>`!uY/!u%,q!u%:mfife!u%&a!yl1!u%X!#E>%!wY%D!t~&CQ2If1!t~9a!t~%1BQ4tf1p!$Er9!%L|$OQ3!sJ%!$Er'|Q1BQ3S!s>$Q2@Q46O!%^g$!$F#+1!t<&!$F#+!s8$M!sZ$O2S4}O!$F#'O2!x}Er!x}%!vt$s!vt:ofkfg!vt&cf_!#4M-!vtX!#Lc%OOS4~p+02F!vw&EQ2If3!vw/g00OES50Q3!#>+:!ze$!tj&d!ze1!tjX!#D_%!x`%G!tg&FQ2If4!tg,Q3g!xa,e!xa$S51!xd&!t2$!xd652!xd,5!xd-53!xd,5!xd:5!xd45!xd+5O2S54!xb,S55!xgG1!%{z+012[!uF,d!{%/4!uC;6!uC,4!uC/7!uC,4!uC:4!uC44!uC+4O2S58!{%01BQ51Q55!uID!y8:rfnfj!y8&ffb!#7Q-!y8X!#N7%OOS59p+02I!y;&HQ2If6!z|-!|g&1:fg!vq/8!vq;:!vq,8!vq/;!vq,8!vq:8!vq48!vq+8O2S5<!vo14t!#J>$!tU7=!tU,9!tU/>!tU,9!tU:9!tU49!tU+9O2S5?!#4GK!x;:vfrfn!x;&j!x=1!x;X!#Db%!~M%M!x8&LQ2If:!x824t!#J^$!vQ7@Q1nQ1GQ1DO1S5AQ5A!vG&=Q4mQ1bg00k4S5Bg00lBS5CQ4!&-d%bQ!s;$nNS5D!st%1!s;%Q!s6%0!s61raO1Q1eQ5BO1O3O3O3S5EO3S5FO4i2n1j!~&$nS5G!x2,=!x2/H!x2,=!x2:=!x24=!x2+=O2S5I!x2czfvfr!x2&n!x41!x2X!#BR%OOS5Jp+02Q!x5&PQ2If>!x5/!#5G$f0!wg,?Q4mQ5FO4S5K!vR,@!vR/L!vR,@!vR:@!vR4@!vR+@O2S5M!}3/!t2%A!t2/N!t2,A!t2:A!t24A!t2+AO2S5O!w\a~fzfv!w\&r!w^1!w\X!#G2%OOS5Pp+02U!w\&TQ2IfB!#5}2!v1$C!v1/Q!v1,D!v1:D!v14D!v1+DO2S5R!w;,!sp%E!sp:E!sp4E!sp+EO2S5S!vy^p+01Cf~fz!v|&v!v~1!v|X!#:_%OOS5Tp+02!$TG%2XQ2IfF!v|2!ur%G!ur:H!ur4H!ur+HO2S5U!zw+!s[,I!s[4I!s[+IO2S5V!vM`G!vR&!vP&z!vR1!vPX!#8t%OOS5Wp+02!$J7%2\Q2IfJ!zN3!u`,K!u`4L!u`+LO2S5X!v;&!sG,M!sG+MO2S5Y!v#^K!v+,!v&&~!v+1!v&X!#6l%OOS5Zp+02a!v&&`Q2IfN!v&3!uO,O!uO+PO2S5[g02F[S5\fQ!$r/39O5!%D|$fQQ2@Q3cO4Q50Q1:Q3rQ1:!v1^Pp!%&0&H!v1&0p+01@f{fwfs!#Ks$!v4X!#LI%!#>J$!$6H%2eQ2IfS!v1/i2o2b!#G\$og03GNQ3!%BU&3n!&@J2Q3RO3S5]O3S5^!vc%RQ1IQ1sQ5^!#>B$Bg02_cS5_!y\$Vp,2lo!%T-%f1Q2iO2O2O1!sX$]!s>$1BQ!sS12!sS%2!sS,2vO2f0!sM23!sM%3!sz34O2g00RNS5`!sX25!sX%5!t#/f1g00P\S5aO4i2p2_H!v%$pi2q2Hx!s2$qf1f0O2n20010!s#$12!s/&Q1sQ3!uU$e!sQ%!s+$Fg03HbQ3oQ5^O2ef6O6Q1aQ!vP+O3p+02L!%T$0fS!%T&&!y9%!%T,1!z+$IQ4`Q!%b<%7O1S5bO2S5!%GC$!u],!wM$Vf0!u]$S5!#|5&X!%/eV!%-RO!%,-D!%+ID!%'a-@!%,rY!%'x+!%+z$!vE%eO3S5!%#;&!slA5f!sl$@!%7J'!%+]\4_Q4aQ4b!wg%!%+7&!t`%g!wo$Q5g!&JM&!%+FDQ!%'h&!%$8L!%hj$Q4nO2S5hg0213S5iO6f0f3f2O>!&Ds&!zK&!zF$!zA0O7p+02E!zm2T!zj%1f!z3%8f4g03J0S5j!&X3C!sp22!sp$!&X>,!tD%2S5!$o6&!&XD3Q3RQ5j!t-I!|e'!t/&!s{5!u`$!su$!slF!#E4$!so1!#Cn$5`!s^D!vm&!}`'!u^&!~A+!%0Vk!|0E!%7s'!%?TA5!&^6$Vf0f!vN$1!s;$m!wj'1!zKSO4!s$&!&V$'!vM/!yr4O7g02N>S5nQ1A!#@R'U!%vb&1D3S5!y@$pg01EEp,2niQ2Mp,2tip,2nop,2aop,2top,2p1p,2p2O8S5qp,3Hzsf9f5Q50g02OXS5rg02P7S5sg01FSS5tO1Q!s;%WS5uQ3oQ5pg02QlS5vf0!&WH$012IQ5`!&Uf$Q1wQ4pQ5vQ5s!%<m3!&'c,5wO1S5x!s2%yO1S5zO1S5{O2S5|!{d+}Q1VQ2iQ4pO2S5~O2S60Q2vg02RLS61Q60!tD/g02S7S62Q2MQ5yO2S63O2S64!su'65Q5~O2g02STS66Q5}Q5~Q!s<$g02T<S67!{g'VQ1If!#>Q$!%IP$I!%A#$TaS68Q1V!#;V$O1i2r1y!sM$!&N|$FS69Q5|Q64g02U?S6!&V|-!s%+w!t+0!s19w!sS&32!tH%Ue!tS+VH!%K0$0O2O4!}8&!%+x$IS6;Q4pQ4p!s^%!vW$Q5{Q63g02VlS6<Q5r!tX,5vQ5v!tP:5r!sj&!xX&2!uW'=Q5zQ63Q6<!sD$!su'5s!sd0vQ1IQ!wR$f0!sb,>g02WQS6?Q5yQ5y!t0'yO2O<O<OBS6@!~v,!sD%!x++AO<Q68Q5~O1O6g02X>S6B!xZ,C!xy$!&#t&!s:%DQ1u!tV$3Q5yO3!#IN%VQ5y!%s6$6E!sG,2MO!%?c$6FQ63Q1I!#4;Lp-0!s%%Q!xX3bQ37Q4O!%G>/40O2S6G!%GR0}O2S6HQ4SO3S6IO3Q!%G@0!#?i+;!s[$!%T-,4O2S6Jf2g00WES6KQ1IO1O4S6Lf1!sO05O2S6Mf3Q!sJ+O4!#@^Ag00ZoS6N!#6K8!#@'9!%vP87O6S6O!#7?@4@g022MS6P!#@E&!x4$Q!%@U&6RO7!#AJW6QQ4BQ3D!so+S!tu;8O6O7!%xI-!%BoU!%W\+!%KK32c!%<8'6TO2S6UO3S6V!%Hj/!tJaX!srnC!#Dx+!%YW%!z'$W!s4'<O2S6X!%J0'!t;a]Q4BQ6X!sr3!z;;!wGE!wM24oO2S6YO3S6ZQ4@O3S6[!vJ1!y%:9O6S6\!#G$&!#G+Pi2s4__x!#7D$si2t4__x!%=Z$t!s+$Qi2u4__p!#5x$ui2v4__p!#<D$v!#3^<UQ1Bf5!#4k$f1Q5yO3S6]!#56$6Ef6O!'+c&wf1Q!z$%^!&kg$VQ4Wf4!#M6$5Q4`f6f7!sT'4\f8O2S6_!#<D+1wf5!vY$f6O2f7O2f<O!&hmF!#I%/!s+$!'0}$t!s+$Q!s+$u!s+$vf0Q5~!uA&8Q2MO3S6`Q6D!%N},Q!%Nx-f8Q2@f9!%^w%!%O-8=!#Bt,W!#Bb,!#Bn5i2w!&#p%9!s7$wi2x3z!&$S%xi2y3H!s3&yO4Q5a!#_U%!v?'5!#@{&5t!~5%aO2S6b!#:T%!#@N%5p!#bL$vO2eQ!#A~&Q6aO3eg02YDS6cQ5qO1S6dg02ZV!#CLK6eO6O:!#Z6%U!t[$qO4Q!#D[0!tv+tO2S6f!#n>&C!%o@<!s%~!s%K44O1!s$~!s$-S6gp,2jz!#<^$!#q@$S6hp,3Hzzf:f6!#F[/!#F^%yO2S6iQ5vg02[iQ6g!%]u$6jO1S6kO2S6l!#@G'm!xt&6iO2S6nO2S6oQ2vQ61Q6o!t$,6i!t'$\!#@%%pO2S6q!sk+rQ6nO2Q66Q6mQ6nQ!s7$Q!#F0<69Q6lQ6qQ!#EY^6;Q6iQ6i!#C-%6iO2Q6kQ6pQ!#DwM6=Q6j!sZ$:Q5r!s%&!s`'g02\@!se&5vQ1wg02\`Q6gQ4\!#FB&\O2Q3zQ2M!s7&2MO2OB!#D]$s!#D],!#DP&6nO1O6!#CEO!t^'!#P`1!#BL%<f1!#Ak+S6t!%ZM_!#>+%@!#;/r6ZQ6QO3S6u!s=']Q3DO3O3S6v!tA1!#;/94O6S6wO7!#;#MQ!vZ-!%o|$!#9d%x!#c_$!|D-1wf1!#<s%y!|N$Q6pO2!%p=&!#919Qf0Q6n!xM%!%p:3!#7l,!#SzC!#7_46fQ!}_%z!#7R06f!#7R36fQ5vQ6cQ6h!#37${O3e!#6u'V!sq$hO4g02]CS6|!#6t$WQ3oQ5`g03JJS6}!&0U'3Zg03KUS6~g02gdS7!v_%!&vt%!&7+&Q3YO3Q1b!{V%Q1e!z<%3S71O3O1O4!sU21uQ1CQ!'H0&!s='O2S72O1g00D0!#i<&!&&?0Q2>Q72Q1c!s_1f1f0O4O2O3Q!u1,!''D&2O1Q6~Q!u/$f1Q!t`+!x1$i2z2b!#>&$zi2{1!'HU${p,5Hpathp,4HmsgO4f;f7g02^bS73!',#&B!wa$X!wV+!wq$2b!',+,Q2@!#xP$S7!#B2$7S75Q1T!wo&1[Q4`Q1X!sX$S76!#WE%7!t+$!'Gc%Q74!sT'!'F~&!vv$7!sa$W!s9,Q77O2S78!'-$&f!{P+!tv%!sQ&!''Q+!vR$S79O3S7:!u;5!t<&Q79!#Q@$VQ7:!uF-;!#9]-f2Q4`!%yC$S7<O2S7=!zd0f!#~X%v!#5<@g02_BS7>!&M/'7?Q5_!#RR%2j!#BK$7@!yV&IQ2iQ1wQ3hQ2jg02`YS7A!sa,BO2Q2mO2!v-'S7Cg02a6S7D!sK%Q32Q33g02a]O2S7E!&Kq&jO2eO3S7FQ1BQ2n!s=$m!s=$O2S7GQ5ag02bCS7H!t;,IeS7JQ7If0!u[$uf5!%|_$i2|1!&Mb$|S7KQ2uQ3!#3<$|S7Lf6!&KP$7MQ2|f3!s`&:!s`%!s['NQ2uQ2y!s['Of;!s[&P!#Tx'!xG'!#8_5>!%{zZ!#RV@!%qS07Q!#7I:5O6S7R!#9+g3G!#m;,GO3O3!tS2!#S&;6O6!#8sO_!#8y%B012u!w$4!'JD$!{P%T!#Kj$!{k'1Q4`f2!';3$f3O2S7U!'US+!#K,9!#Jy%f0!|7&A!}:-!s3%Vf@!},&!#Jm$@fAf?O6!#9J3Vi2}2z!&L-$}!#9\3}!tu,:Q4`f9f:!sy+!}\+!s9$ei2~2H!#gN$~i302H0pB2130i311H!s1$1p!#:]?!#:[$5uQ3of2Q7<O3e!#4q1!'M],f1O4S7VO3S7W!#5%-Q7VO3Q7WO2S7XO3ei323HxypB013!|'%!#cI%!#x:,12{01012112X12X!|Q%!#{X2g02cX!#9T4!'3761gO6O3S7Yg02dgS7ZO6O7g01GeS7[fWO1p,6MALLOCQ3RQ2P!#546pQ2S!#sD$7\!&Xi+5b!&QV&!&aa%!sH%]!yD'S7^!s/'_!&Xt/5b!&Xt37`!&Xt/!sk,!yq$LS7a!#Dx87^f7!#3R%b!%x9[!&/1,!&0M^!%x^,>O3S7c!#wo,!%xMD!&/p07]!#wB/!%xK%Pp+02!%xH'!s+$w!zs-!&/vB!sV$i33!#T&$7!{y%3O3g02iZS7d!'=BD!$,<+g02k4S7eg03LdS7fO1p,9c!#V;'7fO1Q3RQ3fQ1fQ5]!$,v-!s1'Q1Kf0Q1bQ1J!#AC,I!u_$O4!$'{$7gQ3Rn10112K00021012{00S7h!vX$KS7i!'OJ4!s%;uQ1:f7Q3!&Gq7!s+>12]!sD;!uN-!tQ0!s<&p-0f!$4h$!tJ$1!%vg$!#C[&0!#D\$jO3S7k!#jf'!sD2l!s?&1w!s?-Q!&wO$fO2S7mQ1Bg03N<S7nQ1Af2!sN2!#HQ$nQ!$G9$!tZ&IQ5vg03OGS7oQ1D!#ph$S7pQ2PO3S7qg03OgS7rQ1Af3!sw'1O!#BM%s!#=q%zO2!'Jz1!tu-1!tu&S7t!#D|,!sD-O2S7u!sp&7Q5]O3S7v!#By$O2S7wO2!vU&0!&Lw&MO2S7xO3S7y!y&/1!y&$i343a0'pB013!#F#$9!x0-KS7zO@g02mdS7{!$5M>!'F2F!s]-!$5s1!$5d$p!$5QU!$%B+Y!#N;$!|G%7iQ7zOO!$74?Vp+01Rp+01N!tN%Q3rp!&9W&Bf}fyfufqfm!teW!$gI$f]!$78$!%6x%2kQ2IfY!$78+f0!tf~!tf@!td$!ta$fY!#}l-lof5Q32!$;3$!ya'Q3r!~]$e!$4G%!$44%!$%O$Q4`f0!#4t3O!$fU&XS7|!&<zW!#tB93|O2!s7'RQ4S!#D=$!#t1>!#se$=!#sICQ!&;1f!#F$+6W!#n,i?!w9$eQ4C!#Fw$6W!#o+m!sr5!uYK5f!&=_-!#n/T!s+$!x_1!&;k%!#Gr$4O!#m0'Q5bf4O2f5O!#lk&6O2S7}Q1Vf4Q4`Q4`f5Q5b!#lj$!#ld?!#l^7!&<//Q4c!#=+6!&<;=m!#l9%!&lN$RS7~!#?DLQ5hQ5iO6g02o7S80p+02jOZ!#;g33g!#6`~!#6`I\!#6`3f!'g,$R!$~Q9!s/~!s/==!s%$nQ1?!s%$!$uj3C!$VD9Af@f?!$He%!'TX,f8f7!vUWf!'b>%OOf2g030TS81Q4kO1S82f!%:G+!&[:$S83!$Nj%@f1O1!$:6/fDf0!#D+/EQ!#Cf9!$=`1!sl$!$6w1fDfof0Q4nQ1f!sH$g031cS84Q1AQ5]fof0O4!#Bg/E!#Bg+?Q7jO3S85Q1BQ!#BA$7m!s+$nQ1Af1!#AyB7qQ!#AR$2!#AR286!#AR,!#@],87O2S88!tN&>Q7xO3S89!#@U4!sX'!sm&9O2i353fc!#@g$5O2i362F!s4%!t:'!%_te!s-$!&5UE!s-$!&9X;jf3!~O7!&k?%7f!&k?+!sn$!&k8%!s+$Z!&:3~!&:3R!}0CEQ!{M?F!{M2G!{M_Ffq!{M0Q!{H+q!{H4GQ88Q!ykIp!yd&p!y^~!y^?!xJ~!xJB!xSL!&7C<!#6]{Q!#6P5!y~=G!y~2H!y~_Gfr!y~:r!y~4H!y~~!y~p!#4V<7!#4V=;!#4V@!&?'~!&?'H!zxCH!zx:D!zx~!zxPI!zx2J!zx_Ift!zx:t!zx4J!zx~!zxj!ym~!ymb!&<e>!ym~!ymMJ!ym2K!ym_Jfu!ym:u!ym4K!ym~!ymh!#5_<;!#5_=?!#5_@!&D<~!&D<?!zgCK!zg:GfC!zg~!zgNL!zg2M!zg_Lfw!zg:w!zg4M!zg~!zgb!y\~!y\Y!&B/F!y\~!y\EM!y\2N!y\_Mfx!y\:x!y\4N!y\~!y\`!#5=<?!#5==C!#5=@!&IM~!&IM6!zVCN!zV:JfFfB!zV~!zVLO!zV2P!zV_Ofz!zV:z!zV4P!zV~!zVZ!yK~!yKP!&G?H!yK~!yKCP!yK2Q!yK_Pf{!yK:{!yK4Q!vC&1:f@!#aM%:Q87!#yt'?!#`:%;!ym~!ymR!#5=<C!#5==G!#5=@!&Nn~!&Nn,!zgCQ!zg:MfIfE!zg&A!zg~!zgDR!zg2S!zg_Rf}!zg:}!zg4S!zg,B!zg&<!zg/A!zg&=!zg~!zgL!y\~!y\G!&M%J!y\~!y\AS!y\2T!y\_Sf~!y\:~!y\4T!y\,C!y\&>!y\/B!y\&?!y\~!y\J!#5=<G!#5==K!#5=@!&TG~!zVET!zV:PfLf!%A@&!%cD$!zV~!zV?U!zV2V!zV_Up+01A!zY9!sA&!z\2V!z\,E!z\&@!z\/D!z\&A!z\~!z\D!yQ~!yQ>!&RqL!yQ~!yQ?V!yQ2W!yQ_V!$81$!yQ<B!yQ4W!yQ,F!yQ&B!yQ/E!yQ&C!yQ~!yQB!#5#<K!#5#=O!#5#@!&Z+w!zKCW!zK:SfOfK!zK&!&@g&!zK~!zK=X!zK2Y!zK_Xp+01D!zK=D!zK4Y!zK,H!zK&D!zK/G!zK&E!zK~!zK<!y@~!y@5!&XgN!y@~!y@=Y!y@2Z!y@_Yp+01E!y@=E!y@4Z!y@,I!y@&F!y@/H!y@&G!y@~!y@:!#4]<O!#4]=S!#4]@!&_in!z:CZ!z::VfRf!$Jp%!&Gk,!z:~!z:;[!z:2\!z:_[p+01G!z:=G!z:4\!z:,K!z:&H!z:/J!z:&I!z:~!z:4!y/~!y/+!&^]P!y/~!y/;\!y/2]!y/_\p+01H!y/=H!y/4]!y/,L!y/&J!y//K!y/&K!y/~!y/2!#4;<S!#4;=W!#4;@!&eNe!z%C]!z%:YfUfQ!z%&!&Wv-!z%~!z%9^!z%2_!z%_^p+01J!z%=J!z%4_!z%,N!z%&L!z%/M!z%&M!z%~!z%+!xv~!&dSR!xv~!xv9_!xv2`!xv__p+01K!xv=K!xv4`!xv,O!xv&N!xv/N!xv&O!xv~!xv&!#3q<W!#3q=[!#3q@!&k3\!ypC`!yp:\fXfT!yp&!&^G/!yp~!yp8a!yp2b!yp_ap+01M!yp=M!yp4b!yp,Q!yp&P!yp/P!yp&Q!yp~2!xeu!&jIT!xe~!xe7b!xe2c!xe_bp+01N!xe=N!xe4c!xe,R!xe&R!xe/Q!xe&S!xe}!#3O<[!#3O=_!#3O@!&ppS!y_Cc!y_:_f[fW!y_&!&dp/!y_~!y_8d!y_2e!y__dp+01P!y_=P!y_4e!y_,T!y_&T!y_/S!y_&U!y_w!xTl!&p?~!&p?-!xT\e!xT2f!xT_ep+01Q!xT=Q!xT4f!xT,U!xT&V!xT/T!xT&W!xTu!#3,<_!#3,=c!#3,@!&vUJ!yNCf!yN:bf^fZ!yN&!&kA/f:!yN~!yN6g!yN2h!yN_gp+01S!yN=S!yN4h!yN,W!yN&X!yN/V!yN&Y!yNo!xCc!&v5~!&v50!xCZh!xC2i!xC_hp+01T!xC=T!xC4i!xC,X!xC&Z!xC/W!xC&[!xCm!~c=c!~c>g!~cA!&|:A!y=Ci!y=:efaf]!y=&!&qj/!,KxY9!y=[j!y=2k!y=_jp+01V!y==V!y=4k!y=,Z!y=&\!y=/Y!y=&]!y=g!x2Z!&|'~!&|'2!x2Xk!x22l!x2_kp+01W!x2=W!x24l!x2,[!x2&^!x2/Z!x2&_!x2e!~A=g!~A>k!~AA!'%w8!y+C!&[G:hfdf`!y+&!&x;/f!,-fX<f8!y+Ym!y+2n!y+_mp+01Y!y+=Y!y+4n!y+,]!y+&`!y+/\!y+&a!y+_!wyQ!'%y~!'%y4!wyVn!wy2o!wy_np+01Z!wy=Z!wy4o!wy,^!wy&b!wy/]!wy&c!wy]!}w=k!}w>o!}wA!'/\/!xsCo!xs:kfgfc!xs&!&}2/f!,7;W!'Jo%!xsVp!xs2q!xs_pp+01\!xs=\!xs4q!xs,`!xs&d!xs/_!xs&e!xsW!whHpQ2CQ4z!vVSq!vV2r!vV_qp+01]!vV=]!vV4r!vV,a!vV&f!vV/`!vV&g!vVU!|C=o!|C>s!|CA!'4/%!wP@r!|::nfjff!|:&!&~H/fF!|:X!'MY%!|:Us!xb2t!xb_sp+01_!xb=_!xb4t!xb,c!xb&h!xb/b!xb&i!xbO!wW?s!|%$~f3!vEQt!vE2u!vE_tp+01`!vE=`!vE4u!vE,d!vE&j!vE/c!vE&k!vEM!{y=s!{y>w!{yA!'7'%!w?7u!{p:qfmfi!{p&e!';20!{pX!#n#%OOf5!xQQv!xQ2w!xQ_vp+01b!xQ=b!xQ4w!xQ,f!xQ&l!xQ/e!xQ&m!xQG!wF6vQ2CQ59f6Q82f2!v4;2!v43w!v42x!v4_wp+01c!v4=c!v44x!v4,g!v4&n!v4/f!v4&o!v4E!{W=w!{W>{!{WAv!{W%!w--x!{N:tfpfl!{N&h!'=x0!{NX!#j@%OOf8Q82f4!x@;4!x@3y!x@2z!x@_yp+01e!x@=e!x@4z!x@,i!x@&p!x@/h!x@&q!x@?!w5,y!w5:ufqfm!w5&i!#3_0!w5X!#\I%OOf9Q82f5Q!'Ga&!w525!w53zf!%rL0{!w5_zp+01ff1!w5;ff1!w52{!w5,j!w5&rQ!%mn,i!w5&s!w5=!|G={!|G=p+01@!|JAz!|J%!x5${!x5:wfsfo!x5&k!'VY$!#Jx&!x5X!#gq%OOf;Q82f7Q!'Hw&!x5+!'Hr>xftf!%_b%!'Pc$!}|,!t\X!#W|%OOf<Q82f8Q!'Hl&!t\%Q!'Hl%@f9!yl3~f5!yl/!w4$!yo_~p+01jf5!yo;jf5!yo1!t@%!yr+n!yr&tQ!%\;76!%\;K7!%\;3!%uu&!%\;0!{#+m!{#&v!{#;S8w!{&>!u>&!{,?D!{,@S8x!'KI1!$Y-$@f8!w{3}f4!~i0~!wx_}p+01if4!wx;if4!~i2~!wu,m!wu&y!wu95!wuL6!wu4z!wuAl!wu&{!#3v=!{Z,8w!x#B8xQ2CQ5Jf>Q82f:Q!'L$&!~,&7f0Q1@f;!wP2p+01Bf8!|P3C!wV^p!,3~&mf8!wY;mf8!|S5C!w\,q!w\&|!w\99!w\L:!w\4}!w\Ap!w\&~!w\;!v]4Cf9!v]3D!v]bCp+01nf9!v];nf9!v]5D!v],r!v]%90!v]9:!v]L;!v]391!v]Aq!v]%92!v]9!{&@D!#4'@H!#4'?!{c$PfBQ82f>Q!'OS&!{c,!wz1E!%LW,!wz&F!wzbFp+021f<!wz:21f<!wz5G!wz,u!wz&3!wz9=!wzL>!wz44!wzAt!wz&5!wz:!ug:Gp+022f=!ug;2f=!ug5H!ug,v!ug&6!ug9>!ugL?!ug47!ugAu!ug&8!ug7!za@H!zaAL!zaETfFQ82fBQ!'R#&!za/!w+6Ip+024f?!w+;5f@!w+5!-1b':fy!w+&9!w+9A!w+LB!w+4:!w+Ax!w+&!%;p7!u=36fA!u=5L!u=,z!u=&<!u=9B!u=LC!u=4=!u=Ay!u=&>!u=5!yA@L!yAAP!yAEWfJQ82fFQ!'Sd&!#=a,!vZ/8fC!vZ5O!vZ,}!vZ&?!vZ9E!vZLF!vZ4@!vZA|!vZ&!%'f5!'JX%4kQ!'JX<!vf$P!vfAT!vfEZfNf0fJQ!'SM&!ve'i371bpB0137g0335S9B!},+!++H$fE!#8t2!%L'<!#=0$kp!#JA$f1Q1Tg02JkS9CQ1Tf0g00=!,cj5!vo$!&N&;7O3S9D!&kO$3!,7D$7f9O!{l$!&cB$E!'bm$!&rn%43!tS$O2Q5EO3!x9&O!xT&!'Z#'9!&%2$M!s>$O2S9!#ZS$IQ1GQ5BO1!t%%p+02<!&^Q$Q1VQ2@f2O2S9G!&S:%3!&e$$f2O1O1O2Q2bO2S9H!te&!-~B$4!&3l-S9I!&b?%382cspB113!-}b$|Q7[!w6$O1Q7[fFO1!sO%!yd,!ud'F!ud6l!ud6F!ud/J!ud,FO2S9K!ud;=!ud&9GQ!u?+K!u?7L!&66+!u92;!u9%G!u91!{G@Q!{GAU!{GD!#TM4p!'SU'p+01!+kE%p!'SX2fc!#TYW!#Vu%OOfOQ4kfKQ2IfG!#4M1!vZ%H!wt6n!wt6I!wt/M!wt,IO2S9N!wt;@!&f,%9O!ww0N!ww7P!ww<>!ww%J!ww2!tj+J!tj/Q!tj,JO2S9R!tj;A!tj'S!tj0O!tj7T!tj<?!tj%K!tj/!ya@U!yaAY!yaZ!'Z=3p!,\S&!'Z@mfSQ4kfOQ2IfK!#Qn2!wP$L!wP/U!wP,MO2S9V!wP;D!wP'W!wP0R!wP7X!wP<B!wP%N!wP0!tP+NO2S9Y!tP;E!tP'Z!tP0S!tP7[!tP<C!tP%O!tP,!xx@Y!xxA]!xxZT!x},!xx,H!x}7!x{X!#c\%OOfWQ4kfSQ2IfO!x{3!w9$PO2S9\!w9;H!w9']!w90V!w97^!w9<F!w9%R!w9-!t>:!&s@&9_!t>0W!t>7`!t><G!t>%S!t>'!xO@]!xOAa!xOZX!xT,!xO,L!xT:!xRX!#i2%OOf[Q4kfWQ!'ec&!xR/!w&6K!#=35Y!w#7a!w#<J!w#%V!w#'f1!'i>$p+01i!&T;M5lQ5mf0Q2@O1S9b!&LM%9c!&LMM1VQ2!&o'$S9deQ9deQ50Q5rQ!'6#U!s%~!s%m6g!'7&@!s$~!s$:S9eQ5r!&SP%2@!'RD'Q!$`Y'IS9fQ61!sI/Q9eO1S9gO2S9h!s<&6TO2S9iO2S9jQ1VQ4pQ!s4%k!'7D@9hQ4p!'7Db!y\$!'5m&!ye$lQ9gQ4o!'7GQ9eQ4!'Sv%Q4oO2O<OBQ9iQ9!'8I&!uI%mO<S9n!'`4~!'`4+6ZQ4BQ6V!'4c'!&o[B!'4/&4oO2S9oQ6xO!'`=%Q!}\,p!}\M!#Lg$9h!#LJ%qeQ!s&'6cQ3cO1g0367S9r!-;Z~!-;Z4O6!'w/'V!'w/&f2!'D%$p+01f!'ds~!'ds26Z!weNf0Q9o!wZ6s!wZM!#68%4pO2S9te!s5&5!s5$u!#6C&!'H[%!~=,5p!~=9v!~=&5|!{F&w!}R$4!s4&x!}wA5|Q64Q6@!|6&!|'%yQ6CQ!'\0Z!t;'!wY2!'?WD!'Z@P6wQ!'Y@>6SQ7R!'XS0!}^@[!}^0!'>{OB012uS9z!uu1UQ1Bf2Q!'R-,3!#H@$!'=N$yf2O2Q6^O!'>s;!s+$uS9{f0Q6`Q6D!'PA%O!-Py$!'O}G!s+$!&{W$x!s+$y!~n%5|!~n&|e!t_&4pQ6a!#XQ'}!s=$6b!s5&~eQ6dQ6e!}l-W!'Ne&S:0f3!'>{$!}o~!}o:u!}oQ1wQ9o!'Le$:1!}z5:2!vZ-!}zI!'M_%tO2S:3O2S:4!~,'6fO2S:5e!}T&6l!}F%:6!s4$q!s4&7!'LkGs!}T/:8!#:Y~!#:Y,v!#:YVQ:1Q6pO2S:9!#:Z7::!w&M!zj%6l!zD%:;!zj':3Q6k!zj':<!zj%z!s5&=!sL'6fQ6{!sL+>e!zy+X!'Fi&S:?f3!zs$!#G{$YO!$7C+!#vj0ef[Q7h!#vD3!#h}+f1Q1!#hz%p+01V!#h}$:@Q!#h}7]!#h}K^!#h}2:A!#h}7S:B!#i$&p+01U!#i'$:!%g@5!ts/!/>g%1:7S:Df2O1O2S:EO3S:Fi395Hre!/R;$39i3:5Henv!x>$3!se$e!vG7f!%UG$!#ye3!tD4!uN-O2S:GO3S:HQ!''x2!sD&!-`W&7t!''h$:J!vj61!vjL2!vj'K!vj-!''<;2!''<&:L!''<5!vS&M!sp&!''<%:N!w_'O2g03Q5S:O!uy,W!uy1!si&PO3S:Q!uy4!sD&R!s?&:L!uy&S!uy,^!ty2!uy=_!sP'3!uy'T!uyG3!uy+U!uy6!-EC$:V!uy2W!uw'f0!'L0$39!s+$:!sL${f0O1!yR1dfZ!+-14!vT,!%-m%:X!#ma%!st&i3;1!$If$3;01!{M'1fNfE!{x/S!'/X%:D!zz$O1O2O3S:Y!#qz%!sC/f!uF%ZQ1:!#t@2g!vl$kQ!||$!'0A6!#X>?g!#X>@k!#X>Ybp+01^p+01!%-|&1p!',<'p!-B<&!',8+!#XAWu!$TI$OOfeQ4kfaQ2If]!#XA-!#3-&<2c!wf%<!v[3!%4>+!w50gO1O2!#6-%[Q!#6-7\!#6-K]!#6-3\!#x,?Q:!$vL%:!${X5!u4%!sO$!w~,!,I;$>!s6%f0O2S:^O3S:_!y`$!xa,!sI+!yc$`!xi0!{\/if_!#9QKQ:!&#%%:a!vG9a!vGLb!vG4b!vGA!wy'!#7:$!vS&!$nx5Q!#4o24!#Kx$O!s6-Q2f!#:S$d!yL%!#9K$i3=3rin!yS$=!vC1hf^!'@e5!uY&3RO3S:e!#9k:!u0+!wY,2O2!tc$!#6r$!zV$!#6_$!#6T-_!#6TK`!#6T3g!vj-!#5_+!#eS%!tc:3O2S:hO1S:iO2S:j!#8s03!#4`&!'@e4!#6~%!'@e&:U!v}$!u?,`!#7m1!u?=a!wj-!u?%m!#8mF4!#8m%!#8j5!xk$S:n!#8j/!v++:d!$OY$!v-85O2S:oO1S:pO2S:q!v-15!v-'r!v-46!tB%sQ!'Cm26!tv'!v>1c!sF2!v>=d!sP'7!v>'t!v>G7!#<,'u!vA6!-?|$:v!vA9!uS3!sT&w!x['u!#>M%x!uF,d!tF2!uF=e!sP'8!uF'y!uFG8!x^=8!tm%z!#>J1{!uD:8!~z28!~z-|f0!sS19!t&%}!xF4:!v~+~!v+%;0!v+,g!sL2!v+=h!sP';!v+&;1!v+G;!tL';!v/7;!u'$;3!v/1;4!v/0;!'K@%;5!u-,h!t-2!u-=i!sP'<!u-'6!u-G<!x4=<!u'%7!u'28!x28<!x22<!x2,;9!x2%!tC,=!}9/S;:!uf,k!sI'>!ufC!07R&f?!uf';!ufG?!wn+<!ui6?!ui%=!ui2>!ui$!'w'V!s%+!+;D7!t;$?Q!+;'J!'w^%f2!s6'Jf5!+:`-f!sU14=f5!sP'M!sP2!s40S;@!'xU_!-hi2!-\:$<O1S;A!vo%BO3Q3EQ!-T4'!'EoCI!sHD!+UeVDQ3EQ;B!tS'6O!+9Xg!ul,!#;-$;!'hF';D!t,`;!+9k3;AO2S;EQ4@!-^_+;F!'I]e!'|?'S;G!'`CE4gO7S;H!+8U+S;I!'IQT!s+$!+8J%!|B62O!-mr$4!#=B&3P!#3}'f6O2S;J!02u$VQ4W!'Iq%f6Q4`f7!0/J$Q7}Q1BQ;JQ2Of6!#4=%!#|Q-!s+5S;K!#e`9!+7`5f!/84%!'Iq+!'JB2!#3\$GO1f9f=p+048!+7J8<!#^V$!#^SLi3>3_H!#My$>i3?2H2!s2$?!'ih'11!+bs$!+b|'p!$Ap+~!sLHp!sLB!#Tw&+01if0fRf2O8!se-{!#Hq%:_Q1BQ:I!#8k,1!#8k,!$?$,2{S;M!#_b9hf^!#M7F!#M%:!#F|'!#M%Ca!ts-f0O!$V0;!#Ld6!#P96f3Q:^O3Q!u_3!$=d$VQ2MQ:D!#I4$Q2O!s2&!'lg%4\O2S;O!vG%Pi3@4HrinpB113@!#MJ-!v?$!vT7i!&%+$!#M&C:`!tN$:GO3S;Q!wv&1BQ!#_I-`!x+0!vaH2!va4!#^Q-!vL7Q:h!vM9Rf0f3Q32!sR1!#?q&:l!yt-3!yt+!'q&;!vw%S!'q&+4\O!'q&&;OO2S;!$?r%S;U!s/'V!'pz/4\!'pz3;W!'pz/!sn%!$<8,2LS;Y!#>r8;UQ!'pv];H!#7YC!#;]A!-r//;Z!'qKP9O3S;[!#v2&7S;\!'qNF!-zR$4h!x/%!vQ$!+rw+!{Z']!#73-f0!#Cy-;O!'qe_pB2133!s+$@!}@-i!}<&i!tQ+^epB0!|~$!#cBDgf]!#cB:!#R9,!+4G%O1O1S;_O2S;!%?l%;a!{y8!sW,!|%$S;b!|+4c!{P6;SQ;VQ;WQ!z3E!#};2!#DI$!z5,!yk]!+Ve&!#BwG!yZ,!yU;!wp,2MO2Q;TO2f0!xue!s},;_!xo%;_!xo+d!xo6!#h85Qf1!-jG'!#7|%p+01h!#8#+!s5&!t#&p+04;!$cg+!$Ye&h!+9U$+02S!,+:$pQ1fp+01np+047!$d@/h!sM04nQ1fQ1eQ1rO1fN!'kP/5d!zq$X!y=a!#y<\!#FB%GQ5e!'hq$!+n0I!tB$VQ4`f0!'f<$!+n5'f0Q2i!+n0/!xj[!'e6%S;!+g|$s!va+0!ys%!#@_'FS;fO<O;!$hl7!w~%!wy,O7p,8rd_!sP5ip+02Tf_!ww&2ZfOp,4Hrokp,1g!#;%$Q28O1Q3Q!+rm$modeO3O:!09\+!$C,$ZO2Q!/J&7!#n$%j!#n$@n!#n$@!/G^;!$3m%!0BA$S;gg01eJS;hQ!/GT?3hQ2S!#T%%iO2S;j!'~l912]S;kQ1FQ!,7A$0Q2@Q!/GO?!|j&lO1!/3[5Q!/FuR!/@V/OJO!'{:&!-|Os!%2K$OJ!#r2<ep+01ap+01!%nT%!#pA/kO1O2p+01Up+01Qp!/5g&Ip!/4m&Af|!tgXx!%?@$OOfhQ4kfdQ2If`!#rE+g03QP!/Dn~!/Dn7!#4WL49Q!/C`%p+03f!#>gf!t^aH!tI~!tIBLQ!/=@%p+03o!v%h!z<+!/=_<+02F!/=d:!{;-p!/=d/!{,{!%<C%GfC!viae!vT`!tI`i!tI`4jf`!,?j7!#>L}!#Kp9\!#Kp'!#JDK!#J9$0!#J9$0!#At%Q!#J92!zT%26O1!/O41!vSZf?OxQ3!/6//;gQ!#;'$!#:<Wm!#:<~!#:<v!%LP$!/7\~!/7\q;hO2S;l!#<4/!/7<+!/6bs;mfzQ4sfv!%S+'!,oX4<Q;jO3S;nQ1BQ!/64$!/5z$!ySQ2=!ySz!tx$aQ;gfr!/7L/!s5&!/7?-O!%`|1!&~4d!s-&!'{cd!|m$!#Fj?21!%PE@!/6v~!/6vd;mf|Q4sfx!z$8!ysd?!ys~!ys%t!ys1t!ys~!ysU!xb~!xbY!/9/&!#4y2!/9/{f}Q4sfy!yty@!yt~!yt%u!yt1u!yt~!ytS!#4a>21!#4a@5!#4a@!/;y~!/;y^!zt3!/;y~1@Q4sf{!zwyB!zw~!zw%w!zw1w!zw~!zwM!yf~!yfPG!yf:!/>5~1AQ4sf|!yfyC!yf~!yf%x!yf1x!yf~!yfK!#5W?5!#5W@9!#5W@!/A&~!/A&U!zf3!/A&~1CQ4sf~!zfyE!zf~!zf%z!zf1z!zf~!zfE!yU~!yUGJ!yU:!/C>~1!-BK%1@!yXyF!yX~!yX%{!yX1{!yX~!yXC!#58?9!#58@=!#58@!/F6~!/F6L!zX3!/F6~1!-F+%1B!zXyH!zX~!zX%}!zX1}!zX~!zX=!yG~!yG>M!yG:!/HM~1!-Jd%1C!#_l==Q;j!s6%!yQ^I!yQ~!yQ%~!yQ1~!yQ~!yQ;!#4{?=!#4{@A!#4{@!/K=~!/K=C!zQ3!/K=~1!-Kz%1E!zQ>?!zQgK!zQ~!zQ$!#v{$!zT/!s8,!zW~!zW0!yF~!yF5P!yF:!/MR~1J!yF&F!yF>@!yFgL!yF~!yF+B!yF4B!yF~!yF3!#4o?A!#4o@E!#4o@!/PH~!/PH:!zF3!/PH~1L!zF&H!zF>B!zFgN!zF~!zF+D!zF4D!zF~!zF,!y5~!y5+S!y5:!/R]~1!-Z_%1I!y5>C!y5gO!y5~!y5+E!y54E!y5~!y5'!#4M?E!#4M@I!#4M@!/US~!/US1!z53!/US~1O!z5&K!z5>E!z5gQ!z5~!z5+G!z54G!z5~!#4<q!x|1V!x|:!/Wh~1P!x|&L!x|>F!x|gR!x|~!x|+H!x|4H!x|~!#4'?I!#4'@M!#4'@!/Z^~!/Z^$!y|3!/Z^~1R!y|&N!y|>H!y|gT!y|~!y|+J!y|4J!y|x!xkuY!xk:!/\s~1S!xk&O!xk>I!xkgU!xk~!xk+K!xk4K!xkv!#3a?M!#3a@Q!#3a@!/_i{!yk3!/_i~1!-qW%1Q!yk>K!ykgW!yk~!yk+M!yk4M!ykp!xZl\!xZ:!/a~~!0R?'R!xZ>L!xZgX!xZ~!xZ+N!xZ4N!xZn!#3??!&Bn@2!&Bn@!/dts!yZ3!/dt~1X!yZ&T!yZ>N!yZgZ!yZ~!yZ+P!yZ4P!yZh!xIc_!xI:!/g1~!0TU'U!xI>O!xIg[!xI~!xI+Q!xI4Q!xIf!~u@!&H&@2!&H&@!/j#j!yI3!/j#~1[!yI&W!yI>Q!yIg]!yI~!yI+S!yI4S!yI`!x8Zb!x8:!/l<~!0Vk'X!x8>R!x8g^!x8~!x8+T!x84T!x8^!~S@!&M]@2!&M]@!/o2a!y83!/o2~1^!y8&Z!y8>T!y8g`!y8~!y8+V!y84V!y8X!x#Qe!x#:!/qG~!0Y%'[!x#>U!x#ga!x#~!x#+W!x#4W!x#V!~1@!&S?@2!&S?@!/t=X!y#3!/t=~1!/=O%1]!y#>W!y#gc!y#~!y#+Y!y#4Y!y#P!wnHh!wn:!/vR~!0[,'^!wn>X!wngd!wn~!wn+Z!wn4Z!wnN!}g@a!}gAe!}gA!/yHN!xn3!/yH~1d!xn&`!xn>Z!xngf!xn~!xn+\!xn4\!xnH!w]?k!w]:!/{]~!0\w'!0eT>[!w]gg!w]~!w]+]!w]4]!w]F!}E@e!}EAi!}EA!/~SE!x]3!/~S~1g!x]&c!x]>]!x]gi!x]~!x]+_!x]4_!x]@!wL6n!wL:!0$h~!0^i'!0f|>^!wLgj!wL~!wL+`!wL4`!wL>!|{@i!|{Am!|{A!0'^<!xL3!0'^|;op+01j!xO&f!xO>`!xOgl!xO~!xO+b!xO4b!xO8!w>,q!w>:!0,s~!0`^'gQ!0,s>!w;+{!s+$!0,F2!w;Gm!w;~!w;+c!0-f0!s8+!0-\H!|\$!%;t@3!%;tA!0/=6!x>3!0/=|;pp+01m!xA&iQ!0/=2!'eD/!te3!0/8~!0`6'jQ!0/8?;jO3S;qQ1BQ!0-u$!0-c3!z%F31!z%~!z%+g!00'0!s8+!0/y/;r!z+A3!%5?@3!%5?@S;s!'d:+i3A3ms!&U^$A!vr,d!}r+!00I$!0073!voG0!vo~!vo+f!01W0!s8+!01M4;qQ;r!vuB;!}4;!01M|;tp+020!{P&lQ!01M=!wZ+:!s+$!00x2!wZG4!wZ~!wZ+j!02@0!s8+!0262!01s$!01a3!u>G5!u>~!u>+k!03%0!s8+!02wD!ye$!%1D@3!%1D@!zF:!03X~!0b='0Q!03X5!03=$5AQ!01e$!01S3!w|G9!w|~!w|+o!02s0!s8+!02iD!w|$!%$0@3=!w|W!03J|;up!0^9,4Q!03J>!03:$!03$3!x#G<!x#~!x#'22!04H0!s8+!04>0!04+3!u6G=!u6~!u6+3!05L0!s8+!05BB!z5$!$yB@3A!z5W!05{|;vp+02<!z5&8Q!05{5!05i3!wnG@!wn~!wn+6!0710!s8+!07#9!u-GA!u-~!u-+7!08G0!s8+!08=@!yt$A!ytAE!ytVp!08v~S;wp!0^V,<Q!08v@!wiGC!wi~!wi+:!0:>0!s8+!0:4/!sQ%;!0:40!s8+!0:&>!x:$!$j4@3I!x:Z!0:c~S;xp!0]%,@Q!0:c8!v7%=!0:c0+02>fLO3Q!0:Y0+02?fMO3Q!0:O<!vL$!$`U@3M!vLZ!0;0~ROOS;yp+02H!vO&DQ!0;0;+02AfOO3Q5[Q!0:y%!{W&M!{W+!0:}3T!|=EM!|=/!|:%!|7M!2Zf7!&}i%;jQ!'pe@3N!wyAR!wyZ!0<x~!0<x+!0TD&IQ!0<x33B2d!&:]$Bg02KB!w,$!xM$fR!ui+!'r'$3!-F`;S;z!|6&8!#xA$g02Lag02hAS;{!sa$O1Q5og02fGS;|!vo&!&8x,2bO4S;}g02IT!tB%!'rSMS;~O3!&FZ~!&FZ]6Y!&FZG6Y!sS$U!&FZM4!/G\%4oQ6TO2!&Fbr5!t,&5oQ2aO2O2eO4O:!+7423MfRQ;z!{>%!&L;'!&A2/!yg&!yl+p!&A2'O2!su4N!,\~,!z4&O!+3/I!tC3N!s''2EfS!tC,!~D@O!~DAS!~DZ!&4],!~D%Q;jp!&4a$!&4,+!~EX!#cd%!~E%N!~E&JQ2IfT!#7@0!w,1PfU!w,3Q!w,ZQ!s''2H!#I8$!w,&!/p`$!~t%I!'I9&p+01af;f7!'Q/45uQ;g!'Q/,!05>36b!'ZO$<0!zU$p!'Q{$<1O2S<2!/m4%<!/dp,5p!0/t$!'GX$<3O2S<4!si&5Q<1!/m2$<0Q<1Q!s7$!'GEAbQ<4!'\lb!u+$!01:&pO2Q6aQ<3!'\iQ!vS'<!02pD6>Q6?Q5tQ5t!tD't!02X&Q!'^I$9l!/lr$<1O1O6Q!02?%tO!vh%!&jg%!s7&uQ1IQ<3Q5t!029-t!&Sm$!sD+!026&Q<!'U%9!#7>K!'U8G!'Ty96w!&P{AAQ4BQ4A!#6pC!vl$!/l1:Uf!#7&$EQ4EO2O!&Q,%pB!/kV/!zN'f;O2!z?$Q5oQ2@O3!#7V+!&\S$!'SiL33i3C!/Op%1!s7$C!sC$!'T$+!/XP&!|c%6aO3!'S_+:Q:0!}W0J!'Ko&!}W%<f8!}--l!|C&6!u`$p!/w<$<7O2S<8!}-'8!sS'q!sS&9Q<7!|p&6Q<7Q!s7$!'Q7I!zW27!/tK9!&?lj!/aHV!'Qg$!&WF,!sS@Z!'V?/!&WuG!vl$:9!0S_%Q9oQ:1!yw,!'RB'!y$,!#>&T!/rB36z!z\%!#6]$!/r52;g!'RE%3eO:Q:?Q6|p+02KfY!#cj%af=f9Q!/n[$!/mz';gQ1[Q!/mo?;gQ77Q!/mM5!/lP-7=!yo&:!zD%!/l>>!y/;7?Q7CQ7FQ7GQ!/jJ,7KQ7LQ!/iy,!/ih$;!4$8$|S<;Q7PQ;Uf6!/j>%?!/j>/<<Q7Of@!/]^$<=Q2sp+02>p+040O1!'vI%dO1!/jEx7R!/{N^CQ6UO!&_Q0S<>Q7Q!'cT/!t/:7S!t2KY!t24?!/j-W!/i}0f3!#>''f2Q6T!&a/$S<@Q7T!#X$$UQ7!sG'3!06R$1O2S<AO!/j0Af0Q1V!+:s%O2Q2@fFfGfE!'d<&i3D4Hpm2!|U$D!}9-!|m%}!}#-V!s8-!}Q/!/j',<Q4`f;f<!{6%!}6&4p!s7%!&P\$~!t8$!/a$$!/ipApB!#IC,!~=-!|F%5!|F,!~4+!/j?-;gQ7WQ7XO3!&iE$!{J%!/i]J7YQ!/ho$!']w%!#E6&!'LB13W!&n`$<B!'L51!'L$<3Xp+02O!&}r]p+02Q!&}uJp+02R!&}x]Q;NQ;P!#X+%a!#X+Ff4!#X%qS<C!4:D&!vb']fb!#Ik-f5!#T};<D!w,4!vD11Bg03RlS<Efdf9Q2!,fu%!'Ab19!'<o-!';s2:~!';`5:O!/ZP+!'Es-i3E3bsi!zR$EO2S<Fi3F5Henv3pB113Fi3G3GH!s3%Gi3H4Hp!'%9%Hp!'%?4B!'O\33W!#MW$!'OA7!'Nt9!zQ$!'$S,!yiDP!'#b,!'%$2!'Nw,!|E7!'Kq+4O2S<G!'%56Q!#Tj':DQ<GO1S<H!&s\$<H!&X_&!zQ%`!zQF!3;8r!w51\fa!'Sk56Q!'Sk'!wM61uQ!'N{77O2S<I!&v@$!'Nu-7!yc$3!w|$w!s+$x!x&0T!sO-!x&DU!sS'8!x&5{!~k+<Ff4!tv<9O2S<JO1O2S<K!ty19!ty,!'Fn/!{v$Q1BQ!'K+,p+02W!sG-!u1D!'J>-!u12!'J:&O!'H94;!tI+5!tI0!st/!tIDY!sS'<!tI5!$4z%!#3a4Q<Efhf=!#3\,;:!'H9<!'I9%2S<!'jQ6>!#3W9!#3P&f!'O^1=!ul'2OQ<L!'Tk0p+02[!tE2!ut@!'b%'?!ut5>!w=0;<!t95!sd/!t9D!'bj'@!t94!vX<@O!'NS;@!vU8!wq9lfA!#8O:A!#8O-S<M!tZ=B!x4+N!t]6B!x4E<M!v[0_!t#2!v[@!'9j'C!v[MC!u#+O!u#6C!u#4S<P!x^'!ts+`!ss2!ts@!';5'D!tsMD!xP=D!tp6Q!xQ;pfE!xQ;E!#=z>!sM,F!vM+R!t[6F!xN6S<S!xQ2!vV+b!tK2!vV@!']8'G!vVMG!vV=G!vV6T!xF%!tP;!'^8'H!tPMH!tP=H!#98$U!tS0!w~9tfI!w~;I!w~IJ!w~+V!tY6J!w~8W!w~2!v6;g!sm-!v63!sY:!']?'K!sY1!u7=L!vg=L!vg%X!vgFxfM!vg;M!vgIN!vg+Y!tY6N!vg8Z!vg/!$;;-!v42j!tZ-!v4%Q!#Ae%IQ5vQ!0+R$1O2O1S<[Q2PO3S<\!se,k!tT-!,<t$!u;;P!u;+]!u;6P!vn%^!vnF|fQ!vn;Q!vnIR!xF=R!}Y6_!#9#0!#\W+!vC13!vC%`!vC&a!vC,n!tn-!,4N$!th;S!vC+b!tk6S!tk4Q5j!v@5!#~C$T!vC;T!t2+c!vFBU!sP+d!t\6U!wy%e!vL2f!vL/!0_u%!vG16!1:%$P!#F2$<Ef~fSQ2Pf6O4S<g!t~&<b!#>7%h!tn3<c!t[6T!t[%!&9]&7S<j!t^&kO2S<lO2f2Q5`Q<gQ<lg03T@p+030!tI+Q;gQ5`!#8u'30!wX24!x<+!sA0f6O4f=f1O4fbf^f2g03UZQ<kQ1TQ!+sR%!tU&m!w#7V!zG=V!xZ/f1!+XU&pB112FS<nO2g03V3Q<fQ1TQ!t,9W!t,=W!t,?f0O3i3I5lemma!x7$Ig03Vd!t8$!vv%f0O2Q<nf0Q;}Q;~O2!wc-!0Fd&;}!0SA&!0FT';}O3!wy0O2!#e}+<d!#e}%oQ1VQ4p!z#0O2Q2vg03WF!y\&8O2S<pO1Q!$#Y%vQ<pO1O2!#fRx!#fF0<<Q7OQ!#f-'`p+04R!#f-&3FO1Q!#f']!#d`94DQ<>!#e/D4DQ!#dOR!t{-UQ4FQ<@!x=%4GQ!#cu>!$m?$!#W?+kO1fF!0`|-!#cec!t$'`!#7}'!#ch'!sA-O2O2ei3J2H!tJ$3Ji3K2H!'S?$Kp!#d''!#c}Hi3L4cstr!s4$L!#d3/!zT$5!zT6!#d<'!#6613e!sl$1i3M2Hd!s2$MO;Q5`Q<hQ<kfAf0!18m&!|s$Mi3N2H!,$t$Ni3O2Hl!s2$O!#dk,000!#dk$!'d:23E!sL712F!sL+!sF'1!sl:i3P2Hw!s2$P!'e-1!t@9?!sLG!'fH31!'fHG!sL3F!s+$G!s+$H!s+$!'X=0+03Xf0p+02Bp!+8y&ap+01`f:f6O<!t9-!0Rn%Q<B!#?F8]f2!#<%,:SQ:WO2S<q!#>B4!{n$\p+05i!'MV-3V!s'%!'S,&Mf[p!'S,,^f4!'N`8!sY&!sT,O7!0Sh+!$:i$XO1Q3!+iu67\Q7_Q7`Q7a!#zzJ7^f:!#t#%rQ!0?]?g03WkS<s!s1%XTQ1!3Z~%<tQ6GO3Q4SO!'xm&!'y<0!sZ$Q<tQ6H!sM&S<u!'y?1O!'yAK4!'yA@!sE-!sQ1!0A'CK!'tNB!'u}D!'u:D!'teE!'\pCg03;8S<vQ!+Uq%JO3S<w!$#/G<wQ3EQ!0VY/!0@=fMQ!'u3$!#>$$f4Q4`f5!+[I%!1Ol$!$1{$3hf4!yK&x!#h#%x!0WR2!s+5!0@99!'t}:!'Jc$5_!'tq8!0@&%p!$-p+!$%3Y!sh%i3Q!$/k%!#ws$QO3Q!0XXPQ7eQ!0XN8!~L-jQ1f!1],3!sF+O!064-!#qX/!0Xn83iO4S<y!sg&Z!sg$!s2%YO1!#r+4!x`$K!0XvS!'YF%iO2S<z!0Y%~!0Y%8!0Xa$!0XN93i!#b2'{Q!#_8&!0XI0!vC%!4Yh$!#8p,!#L5$7pQ3iO3S<}Q!0Wt-S<~!#M_<1!tF&S=0!#HZ$!0Wd+S=1!xL:]!1xs%!#r:'!+NG7pB!0W[8O@Q!0WS9j!yQ$!0GqR!$E01!$Dy$!$DeV!#}+'f]!'`I%!{E;Y!{EG!{2+[!{2-Z!{2=!yZW!y?%!y#%!xU+!w~<^!w~a!$I}A\!$I}YZp!0YL'!$I}/!+S:1fuf!xDX!%5t$fa!$J'$!3OJ%2SQ!+SD&!$J'$f0!ti~!tiC!tg$!td$f]!$+I+,2lof7g03Y=Q1I!#v{'O1S=2Q=2Q;iQ3!+|E&1:!#:7$Q=2!#PvO!'ngo!#>;$4JQ3GO3Q6PQ!#>>,!$=pCuQ1I!'i^$f0O2Q3hf0!4I]$!5+q$!0mA$!'nrfO!0Kv%Q;jQ<z!0^u/!0^J7!vYM!0VX%!$VbZ!'pZ%Q!0Ve$G!0Veg!#5rs[f`!#5rA\!#5rO^!#5r,]!#5r~!#5rBa!#5r_f!0Y`~!0Y`~!$z%5!0Y`}Q81Q;lO1S=3f!-7o2S=!%8+&!-7r5!0Y[4!y^140!y^-o!y^7!$0H4!$ZQ2nfDfs!-/`6!yG9oO1O3fsf!-/v2E!s_$5!zF3!#CS$1!#CS3=!5/U$!#CS,<}Q!0Yg-S=6!zzB!us%!zz0!0S6~!0S6l!s-$m!#?%,^f4f3Q2Bf2O6f!'\B~!'\BM!|UCEQ!zw?!0Y,4!zw22!zw,41!zwX40fF!0C]8!yD91!zw$!0Cv4G!zw9!z_%!zCE!u?$S=7!zF~!zF{!ys~!ysB!y|L!'Ux<!#7S|!#7K5!{O=!0ZV4!{O23!{O-2!{OY1fGfv!{O7=7fv!{64H!{6a3!#6S~!#6S{!#6K,bf8f7Q2Bf6!#6K~!#6KG!{DCH!{D:D!{D~!{DPI!{D2J!{D35!{D-4!{DY3fI!0F,8!z^94O1O3!0FF5J!{]a!u?$S=8!{`~!{`s!{>~!{>b!'X->!{>~!{>M!0\K4!{>26!{>-5!{>Y4fJfy!#7\78fy!z}4K!z}a6!#7\~!#7\s!#7T,ff<f;Q2Bf:!#7T~!#7T>!{3CK!{3:!0\o~!{3P!0\o4!{328!{3-7!{3Y6fL!0HU8!zM97O1O3!0Hn5M!{La!u?$S=9!{O~!{Ok!{,~!{,Y!'Z9F!{,~!{,E!0^@4!{,29!{,-8!{,Y7fMf|!#7:79f|!zl4N!zla9!#7:~!#7:k!#72,j!#EM$Bf>!#72~!#725!zzCN!zz:!0^d~!zzP!0^d4!zz2;!zz-:!zzY9fO!0J98!z<9:O1O3!0JR5P!{;a!u?$S=:!{>~!{>c!zt~!ztP!'\7H!zt~!ztC!0`54!zt2<!zt-;!ztY:fPp+01@!#6s7:!sA&!za2Q!sI$:!za[<!#6v4!0`~~!0`~R!#6n+nfDfCQ2BfB!#6n~!#6n+!zoCQ!zo:!0`=~!zoP!0`=4!zo2>!zo-=!zoY<fRp!0Ku:!z-9=O1O3p!0L67S!sb$<!{0[!uE$S=;!{31!0aJ~!0aJ~!0aJv!zi3!0aJ~!ziP!0aJ4!zi2?!zi->!ziY=fSp+01C!#6Z7;!sA&!zP2T!sI$>!zP[?!#6Z4!0b;~!0b;J!#6R'42fHfGQ2BfF!#6R~!z^DT!z^:!0aR~!z^P!0aR4!z^2A!z^-@!z^Y?!0ak$E!#6IL@!#6I&!0Mr4V!sb$@!zw[!uE$S=<!zz1!0bY~!0bY~!0bYe!zX3!0bY~!zXP!0bY4!zX2B!zX-A!zXY@!0br$F!#687<!sA&!z?2W!sI$B!z?[B!#684!0cD~!0cDB!#60+6fLfKQ2BfJ!#60v!zMCW!zM:!0b[~!zMP!0b[4!zM2D!zM-C!zMYB!0bt$H!#6#LC!#6#&!0OV4Y!sb$D!zf[!uE$S==!zi1!0cb~!0cb~!0cbT!zG3!0cb~!zGP!0cb4!zG2E!zG-D!zGYC!0c{$I!#5n7=!sA&!z-2Z!sI$F!z-[E!#5n4!0dM~!0dM:!#5f+:fPfOQ2BfN!#5fm!z<C!&@-:!0cd~!z<P!0cd4!z<2G!z<-F!z<Y!0c}%K!#5]LF!#5]&!0Q:4\!sb$H!zU[!uE$S=>!zX1!0dk~!0dk~!0dkC!z63!0dk~!z6P!0dk4!z62H!z6-G!z6YF!0e+$L!#5L7>!sA&!yu2]!sI$J!yu[H!#5L4!0eV~!0eV2!#5D+>fTfSQ2BfR!#5Dd!z'C]!z':!0dm~!z'P!0dm4!z'2J!z'-I!z'YH!0e-$N!#5;LI!#5;&!0Rv4_!sb$L!zD[!uE$S=?!zG1!0et~!0et~!0et2!y}3!0et~!y}P!0et4!y}2K!y}-J!y}YI!0f5$O!#5&7?!sA&!yd2`!sI$N!yd[K!#5&4!0f_~!0f_&!#4z+BfXfWQ2BfV!#4z[!yrC`!yr:!0ev~!yrP!0ev4!yr2M!yr-L!yrYK!0f7$Q!#4qLL!#4q&!0TZ4b!sb$P!z3[!uE$S=@!z61!0f}~!0f}}!yl3!0f}~!ylP!0f}4!yl2N!yl-M!ylYL!0g>$R!#4`7@!sA&!yS2c!sI$R!yS[N!#4`4!0gh~!#4X+Ff\f[Q2BfZ!#4XR!yaCc!ya:!0g#~!yaP!0g#4!ya2P!ya-O!yaYN!0g@$T!#4OLO!#4O&!0V>4e!sb$T!yz[!uE$S=A!y}1!0h-~!0h-l!y[3!0h-~!y[P!0h-4!y[2Q!y[-P!y[YO!0hG$U!#4>7A!sA&!yB2f!sI$V!yB[Q!#4>4!0hqv!#46+Jf`f_Q2Bf^!#46I!yPCf!yP:!0h0~!yPP!0h04!yP2S!yP-R!yPYQ!0hI$W!#4,LR!#4,&!0Wz4h!sb$X!yi[!uE$S=B!yl1!0i7~!0i7[!yJ3!0i7~!yJP!0i74!yJ2T!yJ-S!yJYR!0iP$X!#3t7B!sA&!y12i!sI$Z!y1[T!#3t4!0izn!#3l+NfdfcQ2Bfb!#3l@!y?Ci!y?:!0i9~!y?P!0i94!y?2V!y?-U!y?YT!0iR$Z!#3cLU!#3c&!0Y^4k!sb$\!yX[!uE$S=C!y[1!0j@~!0j@J!y93!0j@~!y9P!0j@4!y92W!y9-V!y9YU!0jY$[!#3R7C!sA&!xx2!xl$8^!xx[W!#3R4!0k'f!#3J+RfhfgQ2Bff!#3J7!y-Cl!y-:!0jB~!y-P!0jB4!y-2Y!y--X!y-YW!0j[$]!#3ALX!#3A&!0\T4n!sb$`!yG[!uE$S=D!yJ1!0kI~!0kI9!y$3!0kI~!y$P!0kI4!y$2!%`:,4Y!y$YX!0kb$^!#307D!sA&!xg2o!sI$b!xg[Z!#304!0l4^!#3$+VflfkQ2Bfj!#3$-!xuCo!xu:!0kK~!xuP!0kK4!xu2\!xu-[!xuYZ!0kd$`!~wM[!~w'!0_J4q!sb$d!y6[!uE$S=E!y91!0lR~2CQ;o!w]S!0lR4!w]2]!w]-\!w]Y[!0lk$a!}T8E!sA&!wD2r!sI$f!wD[!%h14!0m=W!}L,ZfpfoQ2Bfn!}L%!wR@r!}C:!0lT~!xdP!0lT4!xd2_!xd-^!xdY]!0lm$c!}CM^!}C'!0a-4t!sb$h!x}[!uE$S=F!y$1!0m[p;pf3!wLQt!wL2u!wL3`!wL-_!wLY^!0mt$d!}28F!sA&!w32u!sI$j!w3[`!}25!0nFN!}&,^ftfsQ2Bfr!}&%!wA7u!|y:!0m]~!xSP!0m]4!xS2b!xS-a!xSY`!0mv$f!|yMa!|y'f!xl4w!sb$l!xl[!uE$S=G!xo1!0nd_;tf6Q=3!0nd_!w;2c!w;-b!w;Ya!0n}$g!|h8G!sA&!vz2x!sI$n!vz[c!|h5!0oOF!|`,bfxfwQ2Bfv!|`%!w0-x!|W:!0nf~=3!0nf_!xB2e!xB-d!xBYc!0o#$i!|WMd!|W'i!x[4z!sb$p!x[[!uE$S=H!x^1!0omQ!x<3!0om~=3!0om_!x<2f!x<-e!x<Yd!0p-$j!0p-6=H!sA&!w{2!wi$8r!w{3!%reI!u+%!wx1!0pX>!}P,ff|f{Q2Bfz!}P%!x4${!x4:!0ol~=3!0olB!t\3!0ol~=3!0olc!yn2j!yn-i!ynYh!0p,$n!0p,6!y,9i!~&%I!s]&!z21!tu&BQ!0p<-!z5%!%rT$!0p</3iO!&k`3<}Q!0o}/!zcBj!zc5!0p<<=J!zf0!'S$$!u%%2Bf1O6!+2<&R3ms!&Nm$!0D?$!0oWG!wc2i!wc-h!wcYg!0op$m!0op6!v,9h!#7i&m!0p18!0o|-!w]/5!w]Gz!w]7=I!wD1!0ocH=J!wN<Q2CQ;uf>Q=3!0o[46f!0o[P!wZ2m!wZ-l!wZYkp!0ot%21!0ot6!w]9l!w]&21!0p5;!0p$-!w`/9!w`G}!|?M!uy$S=K!w|1!0p'a!w,2n!w,-m!w,Ylp!0pD%22!0pD6=K!sA&!vl5DQ1BQ!0p7-!vl/:!vlF91!vlMn!#4,3!0p7;!{V,np!7'^'!{V'vfBQ=3!0oN46!0oNG!wE15!&+/,4!&+/X4op!0og&5!0og6!v'8!tF%!sZ&!w^5G!w^$3!w^9=!w^G4!w^L51!{L%L!wa1!0ovI+05!u$%p+026!0ov6=L!sA&!u]5H!u]$6!u]9>!u]G7!u]M2!z=5!0oi8!z;+52p!73c'!z;'wfFQ=3!0o$46!0o$1!sd/28!0o$6!tt94!y-'9!0oA;!0o4-!vO/A!vOG:!vOM!%r1%M!vR1!0o7A=Mp+02:!0o7;9<!u39B!u3G=!u3M!%l?4!0o&7!xZ,6p!79S'!xZ'xfJQ=3!0nA46!0nA'!tJ97!x2'<!0nZ;!0nM-!u}/E!u}G@!u}M9!x2%N!v$1!0nP<;lQ1:!v4-:p!'p?&P!v4'y!0mg86pB0137Q9Bp+058p!0m]&>!0m]6!#7'1:!#7'+59!#7'7=Np+01op!#Gn$f1Q1TQ9DQ;|p+05;!/<u$!tO$!0m=Ko!0ea/!0m'$!0ly39OQ!0k~&pB!0dl:!0kxP20!tG1J!s+$!0k\29SQ!0k-=?!0k-8!w},;p!/~E&Q!7uz'!#N~2p!0jE~!0jE-;l!0jE46!0jE>22!vA1M!s+$!0j%29WQ!0iP=B!0iP;!0i>$!0i439ZQ!0h[=C!0h[6!w6,?p!&T_&U!w6@!0gr~!0gr-;l!0gr46f0Q!0g`$!0gV39]Q!0f}=F!0f}9!0fs39_Q!0fB=G!0fB4!v_,Cp!&XE&Y!v_@!0eY~!0eY1;l!0eY4!vb$!0eO;L!0`3&!0e+<J!0e+KM!ss'!0da<K!0da2!vn,Gp!028&]!vn@!0cx~!0cx4;l!0cx46f!0cx8O!uv'!0cX<N!0cX8!+9qD5J!'`nr=Op!6H{$!&Zf]!0dq%!&ZfZ!0dx09eQ!0`M$9jQ9kQ!0]L7!tiNp!ti_O4Q!0\,1=OO1Q!0\$?!woz!0\+2=O!0\+0h!vEas!vE_Q9teQ!0Ze4!0ZE$9wQ9xQ!0YVC!tzNzQ9{!#h@$1If;Q2MO3Q6Df;Q2@f<!0V%-!+%DTpB!+%959|eQ9}eQ!0Uj0!0UZ0!wEa!0T4%!wE[:4eQ!0S}%:6Q:7Q!0S67!t]N:!t]_O4Q:;eQ:<eQ:=eQ!0Q=$!0Q,&h!0Q,F!#eH-!&d/25!$k]%P!s5&!$n#H!#dP,1Q1BQ:!%\=3!#L4$]!#L4E!0QE/!#L4AQ!t{%Q!#L4+S=RO2Q!0Q\7:Fi3S5Hre!8|Y$3Si3T5Henv4!s5$Tp!0Q8>=P!#[64Q!0Pm$!0PZ'=!7U1%=S!uh61!uh>!0PCK!&{`$T!&{`$!0P0+S=UQ!u{/O2Q:OQ!0O`$!0OM'=T!tl&V!tl,^!t'2!tl8!0O6K!tl%W!tl&!0N{'S=X!x,:R!#T:0!#Nj'S!s+$T!se$!0O<9!sg%NO1!w]3!0O3'!sk&!xw$!0O-6!0Ng'!0NU?!ye$!0NU7!#B2+Qp!/eV%1g!#B2?!0Ml~!0Ml7;l!0Ml46!{b'U2e!vG%U!ur3!'vF$!0MO,!}y/\!}yG\!}yMP!#Z-3!0MN=!0M%3!0LtA!#5@?!$hk,5S!#5=Xa!vB9a!vBGb!vBMU!vB5!+$]6!0Lj%S!#4}$i3V4rout!xR$V!v:1!0Lk:!tz$!}R-!#5J6!'|T,!#3Q-_!#3QFg!uj5!~z;S!uj41BQ!0Kq$!0K^'=W!'qF0!0K^0!tS;!0KGK3iO!'U#%!0K4,!t|9!$mI1!0KM$!0Jg$!0JT9!'5s'!u4,c!sF2!u48!0J=K!#74$!'cM%!0J&,!u79!$c-1Q!'||'2OQ=Y!tw2d!t62!tw8!0InK!w,-z!ttBX!tt/Q:|f0Q!0I39!v}6g!sF2!u+7!0HnL!v}%Z!u/%!0H[,!u/9[!u/0!vu&Z!to2h!t-2!to86!toG<!vu0!0HD,!tl9\!tl,Q!0H/8!vm6!0H+/!t|;!0GmK!t|-=!t|B_!t|-!+Q+h!'NJ8Q;?Q<uO!0Gt;!0Fgj!'3m$;BQ4JO3!0FZ:!0AI|Q!'JD$fO2Q!0@>vJO1f<f@p+07d!0@>D!#M&YpB013>!s+$!0@C~!0@C2!#E~&!0@C:Q;Mp+07cp,!'Vy+5Pp+01g!'WY'V!8zo$!'WY&jp+07_!#xx&!sR&!sM/4n!0'`-MQ;eQ!0#p=!t6%!t1,!0#p4!#F>-2Wf^!t/&2ZfNp+03X!0#P1h!0#P$!#Pk75Sp+04J!+CE`4L!yP'!+CEE4!0w}-f!+CE]p+02]Q2@Q!+B-35Xp+02^Q!+Ac3!#An&!0B~/7!+=H$!t}21!'s2%2b!'^/+!']|<!$qb&!s%z=Q1?Q1F!'Px-!9K-&2f1f3Q;{f\O1fSfQ!5{}$uQ1:fLQ<zO3S=[Q1Vf2Q4`!9MG%UO2!4w47S=\!#\0$Q2l!sQ&VO2!8h&$2MO3S=]!$=h&!+kp:f6!'>\Q!90m'RfQ!96e&!98{&f@f?f7f6f8f5!'>&8fa!#8+$!tQ,!#J\;f!$UD&f!$UA7!zA$!'=y~Q;{f!$J74!'LjQ2CQ2D!94@+!93d&!95z&!988&!vg8!&Zr%OOf!+A8&!'YV%O2f9Q2If8!#Q$+S=^!9afM!9L}%!s+$4i3W2fcpB113Wi3X1F!s1$!+ZO$`!s+$a!s+$b!s+$ci3Y3s1!1,5$Yi3Z3s1!#m4$Zi3[2s!+J5$[i3\2s8!s2$\i3]2s!0y^$]i3^2s!#R|$^i3_2s!tY$3_i3`2s!#[i$!tB%C!s+$D!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$]!s+$!9SG$!9a<$k!s+$l!s+$!9pM$1i3a2gppB113!uP%2i3b2r!s2$3b!#4F/22fh!z`/p+023!zc0!&em&f!&ejG!$-6:!sm%!#4k$iO!$-32!9F[%!+G1/p!/|i$O2S=_Q7!,O^%!#S'4k!#86-!#Dn97rQ!0et-1!+6X9!|09;!#PP4!tv45!tv%!0GZ$!#['6S!ty$!+U2G;!#nQr4!#\R%f<p+027!vv$!#\O>21p+01mp!,^H$F!08112!0rF$=ap!00A++01Yp!00<6!#\hUp!00p,fxOOftQ;lfpQ2Ifl!#\n-i3c3GH!|_%!~:%Si3d3Hk!s9%!#Wj$Ti3e3MC!#f#$ei3f4Bin!+UN$!|u$3!~i%G!s+$!+UR6+05S!y$'!#=d-Tp+04K!0Wn8!0WS9!#?{/1!#?{N!0WY@Q;RQ;^!#?f+^!y|E<H!+T]~5Yp+02_!#[`55Q!+T`:!sJ'!+Wl/<I!#A=@c!#A=~!#A=l!+U&+\O2!#AH,=[Q=\Q!#@O~!#@OW!t},aO!'F;%b!#@]G!s_,cO2S=!#@k&!s=,bO2O1S=d!#@y~!#@y<!tV,f!uN'e!#A/^!#?v\pB113W!s+$!#?k;!sD$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!#?9~B!9hK&!#?3&!s2$!#?,13fi!#?,24!y30<JO1S=f!y%28O2!#?<\=f!#?8$cfj!#?84!6uF$uQ1:Q=a!#>~=l!#>~Km!#>~W!ub,;O2S=g!#?49=_!#>z@l!#>zFQ=g!#>{t!vv+!x^08fn!~hG>!|y'h!s=0=O2S=i!#p;op!x6Lq!x6b?O2S=j!uM%k!#p]D;N!#B^%!sh,@O2f!zx$;!#Bf?6p+022p!7V=$!#Bf/!1;`%=lp+0!#[7$!#xc,p!5Md0!#BcZ!#y</OOfyQ;lfuQ2Ifq!#Bf0g5H!#s#$113g!s+$!#sA%!y>$!yS79foQ=h!#AqA!$%5-p!#An-!xKI2!xK;UQ!w|2;Rf:fA!0q~1!wr+AO2S=m!}`%!#?n9lfB!+N90<N!#d7$!+`T$!#?~+!sh<mfC!sh2O!sh&Q!sh/!y_4CO2Q:op+02>!y`@9p+025p!7V'$!y`$:qp!0a-%!0R[/!#I@1!yQZ!0S22OOf|Q;l!0>k$t!$B;1!v+5o!+aw+!+`e$!sA$\!sG+30fFQ2P!${j$!vM%R!vM&!,'Q$!vE3GO2Q<Jp!79q$!vE>=!vJ,!vE&<Kp!#Lz'!vJ=!vEZ!0VV2!-'x$AQ;l!0+^$x!vH2<a!uy,3!+`;$4O4Q<W!v@&!s?$4fJQ2P!$wr$!v:%V!+UKAK!+PC<K!+V~3!v|6KO2Q=ip!765$!v|>A!w%,!#4}1Q=iO!0an$!#Q2-!w68!w1Z!#QP2!w1%EQ;l!w9%2If|!w43!vm$6fLQ2Pf7O4Q<Z!vp'Y!vpBO!vp=O!vp4!vn4OO2Q=mp!,Mq$!vn>E!vs,!vn4m!vn'5!vsB!vnZ!#UE2!vn%I!vn&EQ2I!vv&!vq02OQ<]!}`&!4+z+!+{C5D!1Q}%!+{=/!+nC$3!wK&!+w++!s>$Q!#}T2D!#ye7p+01D!sI2!#9C;!uA$!sS'E!+kULE!#z#/!xm0E!xm0!#?L>RO!$m#1!y>4SO2!s3,EO2S=np+02N!yK@I!yP,!yK4n!yK'9!yPB!yKZ!#9U2!yK%M!yK&I!yK&!9Xf-6f!y:=F!y:7F!y::G!y:8G!y:<G!sI2!y:@H!sS'!+qiQ!$+&$o!y=%!+qY,!y,?UO2S=pO!$043!ud0H!ud-=o!uT5H!tT2!uT@I!sS'I!uTMI!{h=I!{hLV!{h1!{f4W!{f/IO2S=qp+02R!{f@M!{k,!{f4q!{f'=!{kB!{fZ!#>v2!{f%Q!{f&M!{f&I!#634!xH,J!{-8K!{-<K!sI2!xX@!#b|'L!xXML!{-+r!{-&X!xKHYO2S=sO!$4=5r!u<5L!t<2!u<@!vJ+M!u<MM!zn=M!znLZ!zn/!zl4[!zl/MO2S=tp+02V!zl@Q!zq,!zl4t!zl'A!zqB!zlZ!#BY2!zl%U!zl&Q!zl&M!zl5!vu,N!zV<!,@X'O!x@F!+h?'P!x@MP!x@0!+y],!x0?]O2S=u!x3-!u%/P!t%2!u%@!,Is'Q!u%MQ!zC=Q!zCL^!zC,!zA4_!zA/QO2S=vp+02Z!zA@U!zF,!zA4v!zA'E!zFB!zAZ!#F+2!zA%Y!zA&U!zA&Q!zA2!wx+!,Mk'R!wxF!,B~'T!wxMT!y{1!+z&'Q=bO!,i%&!t=:!,Ch'U!t=MU!t=1e!y#<=d!$=X$!xn%=cQ=!x9$^!xW@Y!x\,!xW4p!xW'I!x\B!xWZ!#E82!xW%]!xW&Y!xW&U!$qM2!vz:!,F-'W!vz5!sY:!|x+X!sY1!wS=Y!}d=Y!}d0=e!#OJ5gO2Q=sp+02b!w[@]!w`,!w[4s!w['M!w`B!w[Y!#A,3!w[%a!w[&]!w[&Y!$Zs1!,3=-!w$/!9h_&fZ!w$'Q!#Og%IQ<[Q3iO3!sS,!,Fw'[!,3'B]!wM=]!#63Kj!#63&!wn4kO2Q=up+02f!wn@a!ws,!wn4u!wn'Q!wsB!wnZ!#>/2!wn%e!wn&a!wn&]!wn8!wF&`!wF2!$eg'^!,4-B`!wF=`!wFLm!wF'g03YZfnf`fYf6p+02!z8$`p!$c_&dp+02!s'$`p+02\p+02Tp+0!6F+$Lp+02Hp+02Dp+02@p+02<p+028p+024p+020p+01lp+03IfUf2Q:O!#H-0nO!1LI$!s6-Q2fO2fkfn!#gH:nO2S=!-ms$3fMfEfAfL!-5o$Gf_fqfpfb!:4u$g03[5p!,b>%1`fnQ2PfY!v87=wO1O3fQfdg01obS=x!wp$!9ff-!sR%!9r<+I!$&H/nQ2PO4S=yO3O1S=zQ1wQ=z!6be,IQ!sB$2O4!sz3!uj$!xO,n!#]b%O4S={O3!,4S$Q={!#]R%2!s4%!ur$UO:!,5i-1`!y;2!,5i+!sA0!,5i+p+01XOZi3h3D!9j5$3hi3i3Hb!s3%ii3j3Hl!s3%j!,%[Bi3k3bs!sS%k!,%bdl3Hw!ss%l!,$oBi3m4Hpo!,%k$m!sTEn4Hpo!s4%n!,%sbi3o3D!9mG$3oi3p4Hpi!tW%p!vOEq3Bi!$Q|$q!u+Er3Hl!t6%r!u'G!,--,!sL-!wJ%i3s1!,/b$s!sQ$g!s+$!$q6-Z!$q6327fm!#3L/<O2!$q>4;aQ;cg03\OS=|Q=j!1\h,p+02:fpfxftp!#6E4!#o|=!1CT8+02Zg020<!$441!tB0O3!sD2!1^G,!sL/S=}!#3u2!sD,2S=~O3f<f0fWf2fBfAf3!$1^%hOQ!$2f-3>g01VTS>0!9vAE!t/,6S>!v<%Q3>!+dQ+!s}/Q!sxH!w`'BO2O6f1!st:28g01Z1!svDp,1gg01[@Q2>Q!:$\'1\SO2O8f1Q28!t+'g01]l!t%$!:m&~!:m&X?Q2AQ1c!:lN%2Q4l!7Ft$4f1OQ!,A~$t3ms!66s$!$^t$Hi3u2g!s8%uf0O7i3v3ms7!s7$v!s+$!+|0%S>2!sF%w3ms!%Kx$!,7F$^!+|>%!#@O;!{d-!#@O%;`!{mG!#IgY!|I0OOfxQ;lftQ2Ifp!$Nq,>3O7!'+/&!}r6Q2BQ>3O6e!#3:4!$|]53f1f@!$}p%c!sR-d!#3l+!,y~%f!s+$!,97BB012\!#4D35Rp+04I!1jQ5;aQ;cQ;d!$BH+\!$1JD;_!%=^p>4!$BK2!7j:%!7Wx4!w0$Q;b!$$C;a!$Au~!$Aun!1n[->5!$Av~!$Avd>5O3S>6!$AgE!sP%7Q>5!$5\4S>8!z^$!$AIo>6O3S>9O!$/`+!$A$~!$A$~!$A$~!$A$K1!4J$,!$A$%2Q!x>:!#3R2!$@^$>6!}=%hO!$@L34Q!$@L+`!$@L=!,`['!$;<C!$Xv'!$;<4!y&0!$X'4!2RE$!$@+?jQ2@Q>!%zD/!vJ06flQ>8!u|3!$=rKn!u\Lo!u\J!$=@B!#3y'!$=>$9!#V;?!#QP,!#<j%!$=/$dp!#R[&\p!%R&0p!#o{$!#<jX!%RX/OOfwQ;lfsQ2Ifo!%6_3!$<~36!we77fmQ>7!we4!$<~<n!w,-!wWJ!$<~=>6!$<~1Q=|!2#H/hp!#IatQ=xQ=}!#ID1:h!#Ib0=~O3f>!#Hv,5!#Hv:!#GwG:hO!~Q$!#Hf>1f1Q!#D4$pB!#D,2S>:!#D0N:jp!#D0~!#D0G;!#D0,!xA5Q2BQ>;!#D07p!#PD95fkQ>5!#B{8!yM1!#ED08fnfvfrp+02!%j~$p!3Zo&cp+01_p+01[p+01Wp+01Sp!:'e&!-oM,f~fzp+02X!yR&=}Q!#O/'Uf2f@f?f3!#>k%f!y75!tU%Q!x2?!th-!#I</!tqC!x2Z!uM,OOfvQ;lfrQ2Ifn!x//<!x/9!v{2!x7$<!#IAN>!#IAl!t05p+04=p+03]p+03\p+03[p!$Mh/m!w'$fSfKf3f8O<i3x4Hrd!,b/$xi3y5Hfr0!s5%y!s+$!uK'!'?'$fFO7i3z3Ee!-GO$zi3{3PM!sW%{i3|3ZZ!s3%|i3}3ZS!s3%}!s+$ci3~4Hpm!&9M$~i403Hc!s3$40!#['C413MI!sS%1!sSE24STK!sT%2!#[YC433FR!sS%3!#_7'!sS6212|Q=3g037JS>=Q;h!-ov~!-ov]!:2E5;!:2B3!s%'!7t]$!3Dq,>>!s51?O2S>!2Pc'>A!tPA>@!28OS!t0%BQ2OQ>?!-A{%!28ZqhO!28Z$h!t,&e!x$N2hQ>?Q2SO2Q>BQ2u!sz&2l!s='S>CO2S>D!#J1-Q7>!s\+!7Er+S!%'D$>EO1S>F!s<&>?Q!7Eu%SQ7A!s{,GO2Q>C!7Ep+Q7D!sC%Q7EQ2reS>!/,I%>D!vY$C!:i?&5aQ7H!sn,IeQ>I!,rb:2uf9!-Y`/>JQ7LQ<r!7EB->!sH1KQ<;f?!,e%$>L!-ZS-C!sO/Q7OfD!sL$!%>-9!%>4+g038^S>M!,e]'9J!s-%:3Q1I!#\['2Q;?!,e\&!sS'!2_g&3!:<@'42O2O3Q4OQ4TQ4U!#IW&!%?$&S>N!,e^7!,ej67!7sk%6O2S>OO4f7!,eQ,!,f/,!s=-S>P!,f24!s{03!s{&7O2S>Q!s{27!2`u+!s=-!,f[F!s=9g03:TS>R!#3QU!#3K$jO2S>SQ6P!2D0+O6S>T!3A}H;EQ6P!%BK%!%BH$>S!2_L+5wO!$F6$!2_^+<O1S>UO2S>V!7#V,!2ayY6\!uYB!2Lm$J!#4Z'S>W!t9D!s=9!w$W4J!vu4X!vuI>@!vu34J!vc&5xO2S>YO3!7Lm$!v`L!uM:A!2bp_!#:,$!w#+!%Gv+ZO8S>Z!teE!2eMa>V!w$0!,oBp!ypB!xI0!2e2&>[!,nLZ!s+$ti444__x6pB0144i454__x7!s4$!7v~$Q!#6g;7@g00P?S>\!#9E%1uQ1If4!#9s&jf7!70E$!#9f&S>]Q1Bf8!8Ho%SO2O2S>^Q>EQ!sj'S>_!#:c4f8!7R6%>`!#:Y'!#<#,!7RJ+S>!&#'%Q!,pi$6!#Y~%If9!%uN$1Vf8!7Q<$!7ws$6_Q6`!#_k:S>b!sA;pB!%MhB44!s+$!#`L$Qf0Q>DQ7BQ>GQ2m!,q;;>Cf<f>f?f@!%Mq'4HspE!%Mx1@!#@X+!%wZ%!#@^$}!#@@,S!s8-!%wr-}!v}'C!v0$!#yc$J!s+$!-'y$?!sM$!-i2Y!s+$C!#@'&lQ;h!#@?$!t9$O3O!'%h,59p!#Z`&O!#[\>!$pN-!#O2$!7?j+!,b}%!#NtU!&iM&OOfMQ=3fIQ2If!$Y$/!#MN$!#Mf%!#IhD64Hfr!#Ii$6!#~DGT!#J7>!sz%74Hf!#L=%7!szCf|!,iN&!$'J,!t$<82!#MJ$48!$#r<!sR'93!tS'9!sSE:2F!sR%:!sRE;2!#3}%;!sRE<2!8+=$4<!sRE=2!8+w$4=!sRE>2!:bV$4>!sRE?2e!#5o$?!sRE@2e!uR%@!sREA2e!uR%A!sREB2e!uR%B!sREC2e!uR%C!sRED2e2!sR$D!sREE2e!{%$4E!sRC!s+$U!sxEF2!:g2$4F!sREG2!;0^$4G!sREH2x!s2$4H!sR=i4I5Hpost!sO$I!sa$Ri4J3s2'!s9$J!s9$VO:pB213ei4K5Hfr03pB214!#62$fi4L3PM!s9%Li4M3ZZ!s3%Mi4N3ZS!s3%Ni4O4Hfr!w\%O!s~$!uh+!$6/6212|!#\I$JO6!t8$Gi4P3MI!sh%Pi4Q3WM!s3%Q!uY+!#Wj;R3MU!sS%R!sSC!s+$G!tj?!sy%S4STK!sz%S!w&7!sT1T3FR!sS%Ti4U2j!s2%!y7D!t#EV3H!/L>$4V!sSCft!#6#LpB012!}xFW2w!~L%W!sREX2w!~L%X!sREY2w!~L%Y!sREZ2w!vm%Z!sRE[2d!#4x$[!sRE\2d!uR%\!sRE]2d!uR%]!sRE^2d!uR%^!sRE_2d!uR%_!sRE`2d!#3R$`!sREa2d!#3R$a!sRC!s+$!#6rEb2w!tL%b!sREc2w!tL%c!sREd2w!s2$4d!sR=i4e3Ha!#4v$!#@L$AO:i4f4Hrd2pB214fi4g5Hfr0!s5%gpB213!7pi$!#g/&!#el,4h3Ec0!sP$hi4i3PM!s]%ii4j3ZZ!s3%ji4k3ZS!s3%ki4l3GH!s3%!-Gi$Di4m3Hc!v3%!$CI+!#3W;n3MI!sS%n!sSEo4STK!sT%o!v67!sT1p3FR!sS%!$CH'!#ek;82Q>=Q3p!#ef~!#efm!#eZ$2Q!#e@2cO2S>d!#e@'e!#R;Ad!#e@T!t0$fQ2OQ>c!#e@w3p!#e@$3p!#e@=!#e42c!#e4%f!#e40!s=%S>gO2S>h!#O7-Q7>!s\,!#dv'c!#dv0!se'iO2Q>g!#dv1cQ2SQ!#do'h!v0$g!#do1!sg'jeQ>j!#do:!#d^3>KQ7OQ>L!#c{>!#baO!#aZ32Q!#bB6=!#a~<!s1%>O!#b12!#b3ZQ!#a5_>YO3Q!#`mO!#_|\!#_6Jd!#_6;1;Q>U!#c,&!#_8fe!s_+!#^?/!#[`bpB014!#=9$!#[PB>]Q>^Q!#ZY+cQ!#ZH-fQ!#Z5'!#YHphQ7BQ>i!#YH?gf9f;f<f=!#YHJ!#Y6Jg!#Y6p!#Y&+3p!#Y&2!/cB=1!-@C@1!/cBG!2yT5!#Yk~!#Yk$82!#Yk47!#@E$9i4q3Hk!#=B$!$Y7D4r4Hfr!sT%!$Y8H:!#>>>!sz%s4Hf!#@D%s!szC!#YrN!w?$!#U?Et3!tM't!sSEu2F!sR%u!sREv2v!#IF$v!sREw2v!#IF$w!sREx2v!#33$x!sREy2v!#IF$y!sREz2c!#Kr$z!sRE{2c!uR%{!sRE|2c!uR%|!sRE}2!#^@%}!sRE~2c!uR%~!sRD502!xR%50!sRE12c!yS$51!sRC!s+$!#^fD522v!tL%2!sRE32v!tL%3!sRE42v!s2$54!sRA!#Yc$2Yi553s1'!sY$!wY$3=O:i562MCpB2156i573PM1!s3$7i583ZZ!s3%8i593ZS!s3%9i5:3Fr!s3%:i5;5Henv!s5%;i5<4MU1'!s4$<!#YJ'i5=3G!8>r$5=i5>3MI!u]%>i5?3WM!s3%!#`~+!#KP:5@3MU!sS%@!sSC!sL$!#by'!#YQ;5A4STK!sT%!#367!sT1B3FR!sS%Bi5C2j!s2%!#a0C!t#ED3H!;Vl$5D!sSC!#YQS!#SWD5E2u!sx$5!#bKCi5F2u!yV$5!#a}D5G2u!~1$5!#a}D5H2u!~1$5H!sREI2b7!sR$I!sREJ2b!uR%J!sREK2b!uR%K!sREL2b!uR%L!sREM2b!uR%M!sREN2b!#37$N!sREO2b!zA%O!sRCpB012o!sxEP2u!tL%P!sREQ2u!tL%Q!sRER2u!s2$5R!sRA!#YJ$2[O:i5S3G!8J|$5S!s+%i5T2MI!s2$Ti5U3STK!s3$UO7i5V4HA6!w+%Vi5W3HA!t?%!#ad+!#fz9i5X3Ezn!sS$Xi5Y3Hfd!s3$Y!s`?!uM%Z5Hwant!sU$Z!sUE[4Ea!4%P$5!#aK7!sT1\4Ehow!sT$\!sT?!u;%]3Lc!sS%]i5^5Lcsep!s5$!#a1'!#Bf;5_6Labov!wB$5_!sVE`5Lmono!sU$`!sUEa6Ltrans!sV$a!sVEb5Lrefl!sU$b!sUEc4Lloc!sT$c!sTEd4Lpo!v8%d!sTEe5Lpush!sU$e!sUEf4Low!xO%f!sTEg5Lperm!sU$g!sUEh4L!xB'h!sTEi4Lstk!sT$i!sTEj3Lmi!sS$j!sS=i5k1L!}$$ki5l3Hf!w;%!#bb$W!s+$!/h~$`!s+$!8]q$b!s+$!sP$2!3Q{$!~A%f!s+$g!s+$!8K:$!;lf$!9fd$!u/$2!t$$2mo").
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* gz_look                                                                   *)
(* ------------------------------------------------------------------------- *)

Theorem gz_look_ok :
  gz_look_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof using ERR AVAIL INIT2 FRESH FREE0 FREE MALLOC IRESET Hsr reset_stack rd_frame zri_frame zrd_frame law_below law_img LAWS client Halign Hse Hsa Hsi Hsf Hsm Hsl init2_stack cstack_of gbind_mbind gret_mret.
  unfold gz_look_stmt, gz_contract, call_contract. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hmode & Her & Hrok).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (owned dblocks iblocks (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  change (wz (gzio_pc_u FGz_look)) with (wz GZ_LOOK).
  destruct (Z.eq_dec (g_size g) 0) as [Hz0|Hnz0].
  - destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _ & _ & _ & _ & _ & _ & Hzn & _).
    rewrite Eain in Hzs. unfold gz_zstate in Hz. rewrite (Hzn Hz0) in Hz. destruct Hz as [jz Hz].
    destruct Hmem as (_ & _ & _ & Hpath & Hmsg).
    eapply pl_z; eassumption.
  - eapply pl_nz; eassumption.
Qed.

End Look.
