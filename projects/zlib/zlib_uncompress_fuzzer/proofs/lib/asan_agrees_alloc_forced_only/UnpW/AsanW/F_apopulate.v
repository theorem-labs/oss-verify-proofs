(* reloc-zl14c a6fa009a5ee04f3118d51ca8b8ca4022 *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import MM_syscalls WStr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg AProto ABase AKit AKit2 ARep ARepKit ARepFrame ARefill_iface RT_stubs F_apoison F_acache F_aalloc3 F_ammap F_aensure.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_apopulate () := KReplay.lz_vm "#$k6C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4LibA5ExecF9footprintI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00!t+<4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option!v<45Logic2eq00C56Stdlib6ZArith6BinInt1Z6to_nat!sF<3sub!s}83and!s~>2le!w/>Z01!s`>t!y;<6length!{0t3Lib3Arr6u32arrC:!|8sUnpW5AsanW4AImg5asegs!u]<3appC;!tR};F_apopulate7CANSEC25fvals!vxyMem7mem_inv!z#=add!sC=mul!sC=pow!z&@2!#5P~3rng!t-~F4evtFI!#3R9?!s<2>Riscv!sE+=machine_state!~~<x00!xfx6MState2MS!t,x5Frame3mkRC!#8D?7Z_to_bvK!#6>B!y>u6Common8PropExec7seg_rom!v-~5munchK!#;n@2!#<6<prod!#;k-!sF81!t-B1!uW~5wmono!tO<3nat01C4!#33%9micromega;ZifyClasses7rew_iff!#;]<of!#;]@max!t2B5mkrelC!}%77iff_sym!t,34Znat5Nat2Z7inj_iffK!#=i:1!tMEapp!sK68ZifyInst@!uZ%_!#>@$_eq!t]>9is_nonneg!v1<8max_spec!#3l8or00I!t\5:ZM!u4,!sw$!yD$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!|8/!#:853!{,A2!u{N1!sR66VarMap1t03!sD@2!sD@1I!sD?!wo75Tauto8GFormula08I!vmC7!sQ'0C!su;5eK!#J=/!#4#2uni!t\?4kind!vD8!t|36!sJF5!sJF4K!ulL1!y]>5PExpr!sI8!st13Op2!tg8!sp24!sIE2K!w,A!t[J!sMJ3!vkF3!y-<8B!sJ&!sH6!|;-CZ!sT$Checker_sou!yc?bool!#;L>!sF$1!t@A=!t@0!sR6!|S&4find!#Ie~!#Ie68snoc_inv!#:?78eq_ind_r!#9[A;!#<6%_rev!#94=8inj_succ!z8E3!#>x}:munch_refl!t4~:wmono!t4y!#D~26v_srli!#F~@;bv_unsignedK!#XnC1!ssAD!#Gs%_obligation_!#Tz<6shiftr!w4x7ZBridgeBinr64!uX+_lit!t>~ge6zr_lit!#51C!#>`%!#77>3Pol!#<k7!sG03!|DE!#8DE7!#\~@3Sem5alu64K!sN@5Instr5aluop!szC!#]z&4zext!{r~!{r%8alu!{t%!#T<xStepF<sf_evtF_step!vHHinstr09K!vHItree02!sSO1!#R5C1C!#V<X:fetch_word!#;OA2!t0Z8is_ecallI!vhM0!z2BDecodeC:d!s-$_any!~lx8!x}$ast8sf_congTK!uzY>!#ZB&result!x>4!#=#$4True!#S]u!#9G5xor!#9GA9bv_!#6k$!#8G;4lxor!#5yJ7!#Z^Abv_wrap!#4GM6!#4GIs!#4G~!#4G/xori!#36M8!ucN1!#CI;trans!uV~!uV-addi!|wx4StepD!#=t'!#?e&add!#B<~!#B<'lli!#@lAl!#?T~e7zr_!|Z%!x~L3!#<Y~!#<Y,l!#<Yu!t835!xXy!yo+F!yo7_r!uN~!uN%7!|B&!~qN:!y~~ge;!uv'eqm!{W=modulo!sF<7div_mod!#4?73no!#d~=di!#ry<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3>pow!th$!#dJ$I!#=Q<!#{p<:pow!sf&K!#VN?!#`}/!#Y&F7!t^85Fals!t_??!#5,$_mul_pow2!z6~ge<zb_lxor_ones!yN86!#W2$!sB23Nat3add!#WGA6mkapp2!xU,!ua$8PeanoNa!sl,!#Wb<7inj!}`%!t74!#@[71!#Zh~!#Zh6<fvals_!$%P%!tt'5Lists4List:!sA%_app!x9x3Arr?!$%o$_store_ok!t7yMem2wa!xaB9and_morph!y2Ceq_iff!#At8!#]k$fl!#LHZ!v#|!#@35addi!tvZ<write_to_mem!sjK6BvBase=Z_to_le_bytes!#V]Elow32!y0|3le4!#>g|>!x?%!ua$_4'!#;I<add_0_r!#LA@6!#F@~!#F@,9b_add!#LTw!#Rc/=sf!~Y&goal!#Qx+!#44$7ListDef6Forall!$0^~cF6acc_in!t1z!ug$=rng_acc_litZ'!udC!$<f,!sG90!#D3M7!sRHmsize!#jiy!xb+@sf_install!xj%I!~`D4core!ufC!sO,1!u7~ast7sf!#klx!yA-Beff_fp!|'&intro!utE3eff!usv!te-;sf!{#$co!#r_97f_equal!#>o{<!#>o%write!t4|3up!#Dg,!}52firstn!sE;5skipn!#EL6subC3!#8+$7tactics<!vM&_help!#?]A3inj!$0e>7Inj_Z_Z!#Dv~!#Dv67!#Dv$S!#GR?sub!sF?8sub_diag!#E^69!vp$_all!sD?!$3z,!sD/app_assoc!sD<nil!#zN,!sD-8!xW%_0!#GC7!sC&!td:!sE+!#Gb}@upd_!t6&!z375!w$$2lt!#Kl=6inj_lt!#B;{=!$HM%!#4w$!t5|!#Kq&le4!#Or;sy!$A5x3Tac5dfact!t,|?!#8U$ctx!#8Y%!t7{4ibnd!#ma93and!$SE=9add!|x&!w+|ib!#P1{Tac9!w++!t1|=!$+x$!#MS$!$VMx!$+{$6inside!t0~;!$-,$!uA$!#E_M5!sRG;branch_cond05!#qJH6bv_ltu!#D%~!#w[+!#E8~ast<sf_!uy&pc!#d&<ltb!sC<6ltb!#8#v!$eR-evtF_!$M'5!$U6+!$NN~;!|Z%!#tZx!{N4!t5%!w4@ge!w4~!w4&done!#;$79False_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
Local Ltac Stdlib.micromega.Lia.lia ::=
  first [ OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.LiaTuning.zify_prune_relevant; OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker
        | Zify.zify; xlia zchecker ].
(* [comment removed for export] *)
Local Ltac acc_hint ::=
  lazymatch goal with
  | |- acc_in _ (Z_to_bv 64 (al_space_beg _ + 137438953472 + _ + _), _) =>
      lazymatch goal with RRI : rng _ (al_space_beg _ + 137438953472 + _) 128 |- _ => solve_acc_with RRI end
  end.
(* [comment removed for export] *)
Local Ltac band_keep :=
  ltac2:(Ltac2.Control.enter (fun () =>
    let keep := [@CEIL; @LO; @SPR; @HC; @SP1; @SP2; @SP3; @MU; @MFA; @NF; @NF4; @BG1; @BG2; @BG3; @BG4; @BG5; @RU1; @RU2; @LSJ; @CX1; @CX2; @T1; @T2;
                 @SHB1; @SHB2; @SHB3; @SHB4; @SHB5; @Hsp; @H] in
    let ids := Ltac2.List.map_filter (fun h => let (id, body, ty) := h in
                 match body with
                 | Ltac2.Init.Some _ => Ltac2.Init.None
                 | Ltac2.Init.None =>
                     if Ltac2.List.exist (Ltac2.Ident.equal id) keep then Ltac2.Init.None
                     else match Ltac2.Env.get [id] with
                          | Ltac2.Init.Some _ => Ltac2.Init.None          (* [comment removed for export] *)
                          | Ltac2.Init.None => if Ltac2.Constr.equal (Ltac2.Constr.type ty) constr:(Prop) then Ltac2.Init.Some id else Ltac2.Init.None
                          end
                 end) (Ltac2.Control.hyps ()) in
    Ltac2.Std.clear ids)).
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::=
  first [ exact I
        | lazymatch goal with |- context [shad _] => idtac | |- ~ _ /\ _ => idtac end; band_keep; lia
        | lia | split; [lia|exact I] ].
(* [comment removed for export] *)
Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof. induction W as [|[a b] W IH]; cbn; intros x lo hi H HI; [tauto|]. destruct HI as [E|HI]; [injection E; intros; subst; tauto| apply (IH x); tauto]. Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' HF x HO. induction HF as [|[lo hi] W HP HF IH]; cbn; [exact I|]. split; [| exact IH].
  cbn in HP. destruct HP as [HE|HP]; [lia|]. apply Exists_exists in HP. destruct HP as ([lo' hi'] & HI & [H1 H2]). cbn in H1, H2.
  pose proof (outside_In8 _ _ _ _ HO HI). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.   (* [comment removed for export] *)
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
(* [comment removed for export] *)
Local Ltac fp_find8s X tac := first [ lazymatch goal with |- Exists _ ((?lo', _) :: _) => let Y := leftmost lo' in constr_eq X Y end; apply Exists_cons_hd; cbn [fst snd]; split; tac
                                    | apply Exists_cons_tl; fp_find8s X tac ].
Local Ltac fp_piece8 :=
  first [ lazymatch goal with |- (_ <= ?lo)%Z \/ _ => let X := leftmost lo in right; first [ fp_find8s X ltac:(fp_cheap8) | fp_find8s X ltac:(lia) ] end
        | left; fp_cheap8 | right; fp_find8c | right; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; fp_piece8 | ]); apply Forall_nil.
(* [comment removed for export] *)
Local Ltac transport_after_call segs m m' MU WM ::=
  repeat match goal with E : shad _ = _ |- _ => rewrite E in MU end;   (* [comment removed for export] *)
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; slia ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ (* [comment removed for export] *)
              lazymatch W with context [(Z.sub (bv_unsigned ?s0) (Zpos _), bv_unsigned ?s0)] => assert_succeeds (assert (bv_unsigned s0 = hiq) by fp_cheap8) end; clear H
            | apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
(* [comment removed for export] *)
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


Local Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read asegs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length; lia) ltac:(lia) ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.
Local Ltac astore ST8 i :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let SOK := fresh "SOK" in
    pose proof (u64arr_store_ok asegs mm A ws i (wa (A + 8 * i)) ST8 ltac:(rewrite ?upd_length; lia) eq_refl) as SOK;
    step;
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ (wa ?E) (le8 ?v)) _) =>
      let S2 := fresh "STATS" in
      pose proof (u64arr_write asegs mm A ws i v ST8 ltac:(rewrite ?upd_length; lia)) as S2;
      replace (A + 8 * i)%Z with E in S2 by lia;
      clear ST8; store_done; try clear SOK; rename S2 into ST8
    end
  end.

(* [comment removed for export] *)
Local Ltac by_GC GC := rewrite ?GC; cbn [c_mapped_user c_allocated_user c_num_freed c_mapped_free_array c_count cls_set_mapped_user].

Section CANSEC1. Context {rc : runConstT}.
Definition populate_entry := 0x423e0.
End CANSEC1.
Notation POPULATE_STACK := 512 (only parsing).   (* [comment removed for export] *)    (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
Lemma size_of_class_pos : forall c, 1 <= c < K_NUM_CLASSES -> 32 <= size_of_class c <= 65536 /\ size_of_class c mod 32 = 0.
Proof.
  intros c Hc. unfold K_NUM_CLASSES in Hc.
  assert (E : c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7 \/ c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16
              \/ c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30 \/ c = 31) by lia.
  repeat (destruct E as [->|E]; [vm_compute; split; [split; discriminate| reflexivity] |]). subst. vm_compute. split; [split; discriminate| reflexivity].
Qed.

(* [comment removed for export] *)
Lemma size_formula : forall c, 17 <= c <= 30 ->
  Z_to_bv 64 (Z.land ((Z.shiftr (bv_signed (Z_to_bv 64 (Z.shiftl c 63))) 63) mod 18446744073709551616)
                     (Z.shiftr ((Z.shiftl 512 ((Z.shiftr (c + -16) 1) mod 64)) mod 18446744073709551616) 1)
              + Z.shiftl 512 ((Z.shiftr (c + -16) 1) mod 64)) = Z_to_bv 64 (size_of_class c).
Proof.
  intros c Hc.
  assert (E : c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30) by lia.
  repeat (destruct E as [->|E]; [apply f_equal; vm_compute; reflexivity|]). subst. apply f_equal. vm_compute. reflexivity.
Qed.

Lemma m_divu_lit : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_DIVU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x / y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  apply bv_eq. rewrite bv_divu_unsigned, !unsigned_lit; [reflexivity| |lia|lia].
  Z.div_mod_to_equations. nia.
Qed.

Lemma aclass_eta1 : forall r x y,
  cls_set_allocated_user x (cls_set_num_freed y r) = mkAClass (c_mapped_user r) x y (c_mapped_free_array r) (c_count r).
Proof. intros [] ? ?; reflexivity. Qed.
Lemma aclass_eta2 : forall r x y z,
  cls_set_allocated_user x (cls_set_num_freed y (cls_set_mapped_free_array z r)) = mkAClass (c_mapped_user r) x y z (c_count r).
Proof. intros [] ? ? ?; reflexivity. Qed.
Lemma aclass_eta3 : forall r v, cls_set_mapped_user v r = mkAClass v (c_allocated_user r) (c_num_freed r) (c_mapped_free_array r) (c_count r).
Proof. intros [] ?; reflexivity. Qed.

Lemma u32arr_nil : forall m A, 0 <= A -> A <= 2^64 -> u32arr asegs m A [].
Proof.
  intros m A H0 H1. split.
  - split; [exact H0|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. exfalso. lia.
  - split; [exact H0|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. exfalso. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition fvals (au S : Z) (n : nat) : list word :=
  rev (map (fun j => Z_to_bv 64 (Z.shiftr (au + Z.of_nat j * S) 4)) (seq 0 n)).

Lemma fvals_S : forall au S n, fvals au S (Datatypes.S n) = Z_to_bv 64 (Z.shiftr (au + Z.of_nat n * S) 4) :: fvals au S n.
Proof. intros. unfold fvals. rewrite seq_S, map_app, rev_app_distr. reflexivity. Qed.
Lemma fvals_length : forall au S n, length (fvals au S n) = n.
Proof. intros. unfold fvals. rewrite length_rev, length_map, length_seq. reflexivity. Qed.
Lemma fvals_nth : forall au S n j, (j < n)%nat ->
  nth_error (fvals au S n) j = Some (Z_to_bv 64 (Z.shiftr (au + Z.of_nat (n - 1 - j) * S) 4)).
Proof.
  intros au S n. induction n as [|n IH]; intros j Hj; [lia|].
  rewrite fvals_S. destruct j as [|j]; cbn [nth_error].
  - replace (Datatypes.S n - 1 - 0)%nat with n by lia. reflexivity.
  - rewrite IH by lia. replace (Datatypes.S n - 1 - Datatypes.S j)%nat with (n - 1 - j)%nat by lia. reflexivity.
Qed.

Lemma snoc_inv : forall {X} (l : list X) n, length l = Datatypes.S n -> exists l' x, l = l' ++ [x] /\ length l' = n.
Proof.
  intros X l n HL. destruct l as [|y l0]; [cbn in HL; lia|].
  exists (removelast (y :: l0)), (last (y :: l0) y). split; [apply app_removelast_last; discriminate|].
  rewrite length_removelast by discriminate. rewrite HL. lia.
Qed.

Lemma fill_loop_spec : forall RNG (d : nat) (i ncnt A au S : Z) (jk : list word)
    ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : amem),
  d = Z.to_nat (ncnt - i) ->
  0 <= i < ncnt -> length jk = Z.to_nat (ncnt - i) ->
  u32arr asegs m A (jk ++ fvals au S (Z.to_nat i)) ->
  mem_inv asegs m ->
  0 <= au -> 0 < S -> au + ncnt * S < 2^47 -> 0 <= A -> A + 4 * ncnt < 2^47 ->
  (forall k, 0 <= k < ncnt -> rng RNG (A + 4 * k) 4) ->      (* [comment removed for export] *)
  evtF asegs RNG (fun ms' => exists a4' a5' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 ncnt) (Z_to_bv 64 (A + 4 * ncnt)) (Z_to_bv 64 (au + ncnt * S)) a3 a4' a5' a6 a7
                    s2 (Z_to_bv 64 ncnt) s4 (Z_to_bv 64 S) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x425bc) fc None m' (seg_rom asegs)
      /\ munch [(A, A + 4 * ncnt)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ u32arr asegs m' A (fvals au S (Z.to_nat ncnt)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 i) (Z_to_bv 64 (A + 4 * ncnt)) (Z_to_bv 64 (au + i * S)) a3 a4 a5 a6 a7
             s2 (Z_to_bv 64 ncnt) s4 (Z_to_bv 64 S) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x4259c) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_apopulate ()) [] "#6@5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3g0000g001VS10g0025Q!s-%VS11Q!s%-g0034S12g003TS13g0047S14g004US15Q!s%1g005:S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>Q1=!s%ng005_Q!tm$6KS1?!td$!t\&@O1S1AQ1=O2S1BQ13Q14Q!tc%CO1S1D!sf%70S1E!sD'8!sa%FO1pB1000S1Gg007RS1HQ10fSg007lS1Ig008LS1JfQfRO2O1S1KO3g008iS1Lg009DS1Mg009`S1NfSO2g00:>S1OfS!sW$2S1PQ!sz$g00:ZS1QQ1=fOO2S1RQ1IQ1JfSfTO2O1O3S1Sg00;:S1Tg00<ZS1Uf3!tY$>AS1VQ1=fPg00>^S1WfRfQQ1IfUO1O3O3O4S1Xg00@TS1YQ1Uf4O2S1ZQ1MQ1NfTO2S1[Q1O!s3+\Q1Og00B5S1]fVg00BRS1^fXfUO2!u:$BoS1_g00CLS1`!w3/aQ1`Q1?!s%'!wB$b!sA%cO1S1dO2S1eO2S1f!tL&XO2S1g!tL$]fYQ1^!sh$!yY$hfZO2O2Q!sW%i!zX$L!s]&0O2Q1Of0f\!ve%jg00CjS1kfaQ1]f\!so$hf1O2S1lO2S1mQ1hO3!x=%i201kpB1120g00EJS1nQ1Uf`g00FkS1og00H2S1p!yv'!s//G!s%$L!w|$of3g00HLS1qg00IkS1rf[fZfYfXfWfVfUfT!wg$KJS1sQ1<f`O2S1tQ!s3$Q1]f_!tu&`!u;%uO2!sB,^Q1^f`f]O2O2O2fRf2f1fOfNfMQ1tfL!sO%f]O2S1vfKfJfIfHfGfFfEfDfCfBOOfA!st'`!}`'?!s%-5!s/1!sG+9O1!s$1S1wO1S1xO1S1yO1S1z!s@,{O2S1|f@g00L0S1}Q!~>%~f0g00LRS20Q1UO1O7O3Q!{y$N;S21g00O\S22g00P<S23!#3{$O2S24g00P\S25!s9%f_Q1uO4g00Q<S26Q24O1S27O3f?f0!sy'Q\S28Q1U!s:%S29!wf$!{O$0O2S2:Q1T!s3$f_Q1Wf^f]Q1If`!|&$4!v}%O2i212m'pB0121O2i223a5!s5%!sC$33a4!s5%3O2i243ms!s5%4Q1qQ1r!x^,fRfQfPfOQ1v!x;,[!xW&!zl$!xT/ZQ1^f]fY!xT&NfMfL!x<%!xO&\O2fH!s2&YO2!xP/fAf@f?f>OOf=!xX=5Q1w!x>22;O2S2<f<Q1~f;Q!wj,4!|-%!s+_i251m!|j$5i262fc!s2$6i271F!s1$7i282t6!s2$8i292t5!s2$9i2:2t4!s2$:i2;2t3!s2$;i2<3s11!s3$<i2=3s10!s3$=i2>2s9!s2$>i2?2s8!s2$?i2@2s7!s2$@i2A2s!t<%Ai2B2s!t0%Bi2C2s2!s2$Ci2D2a!sV%Di2E2a!sV%Ei2F2a!tl%Fi2G2a!sb%Gi2H2a!tl%Hi2I2s!tk%Ii2J2s!tj%Ji2K2t!t-%Ki2L2t!sJ%Li2M2t!sJ%Mi2N2tp!s2$Ni2O2g!s2%Oi2P2s!s2%Pi2Q2ra!s2$Qi2R2j!#4g$Ri2S1S!s1$Si2T2au!s2$Ti2U1A!s1$Ui2V4ncnt!s4$Vi2W1i!s1$WS2=i2X1d!z~$XQ!#>80Q!#=2rQ1BQ1DQ1G!#;/'S=S2>Q1KO3Q1PQ1SQ1XQ1ZQ1[Q1\Q1fQ1gQ!#8<%jQ1kf`Q!#7c/!u:$!sm$\S2?!s{%Q!#<#$XO2S2@!#<#%\f]O2S2AO1S2BO3!sO$1g00TCS2CQ2@O1S2Dg00TcS2EQ1NQ2AO2S2FO3S2Gg00U@S2!t&%1!t3%O1Q2C!sm%O1!s?$0g00Ue!s9%Q2Cf1!sI$f0O1!t>&0f1f0O3g00VB!s1$2O3i2Y1y!wA$Yi2Z1x!s1$ZS2IQ2@Q!t`$VeS2J!sy$DO2Q2B!s1$E!#;<%!sU'KQ2AO1g00W?S2L!ts$0!x0'IQ11f0!sP%Q2CQ2Kg00WdS2MQ2A!s%$!t,%AO2O<S2NO<f8O4S2OQ2GQ!vr+2>!vh&]f^O2S2PO1S2Q!vh'!vP$!vV%PO2S2RO3S2SQ!vQ?2I!sz$N!tM&1NO2Q2QQ2KQ!t&%TQ!u?EQ2MQ2P!s%$!u:%P!u:%UO<f;O4Q2Sg00XQS2V!y&&ZO2S2WO1S2X!#>y$!sn$!s7$YO2S2Zg00Y6S2[Q1NQ1Jf_f`O2S2\O2g00YXS2]Q1L!#AS$Q2\O2!x\'E!s7'S2^Q2\O3O2!#@+%2\!uQ%!sO&^Q1NO3O2O2!s[&1Jf`faO2S2_O2Q11p-0!s%%!ul'1Q22g00Z2S2`g00Z^S2ag00[JS2b!{&%\3S2c!sO$>O2S2dQ!s?+\S2e!s1%]ES2f!s1&f!#C#$2S2gQ!s_$g00^DS2hQ2hQ2>!#8c$iO2S2jO3Q!sh$Q!sQ'!sI+2S2kO3O3!{6$^cS2lO2Q26Q2`!{V%2!s0$g00_OS2m!t3%_mS2nQ11f2O2S2of1Q!s@'`KS2p!y-$f3Q!sJ%3O2S2qO4O4g00`iS2r!sF$g00aGS2sg00akS2t!s;'bVS2ug00c5S2vQ2vg00cUS2wg00d5S2xQ!sQ&Q2uQ!sG$Q!sB%YS2y!sB:e=S2z!sB;aS2{!u2%fLS2|!{%'S2}g00foS2~g00gVS30!sL%h9S3!x?%!#GF%2S32Q!s9&6O2S33O3S3!ue%h\S35O7Q!tM9Q!tH$!sb'!#=n$!#H@$3!so$7g00i<S38Q34O4Q35O7O7Q!u]9!t1B4g00icS39Q2}!sq&S3:g00jJS3;!s`7f5O6!t>$1}Q2vO1Q2s!tFU2}Q38Q37!tA&!srD!uQ9!to:6O6S3<!uoB3Q2~Q32!uj+=!tT-!s~:7O6S3>O8O8O8g00jn!sL,wO2S3?g00kPf0f2Q2Jg00lBS3@g00lbS3AO2S3BQ1HQ!s9$mBf0f2O2Q3AO3dg00mn!yw%f1O3O4S3Ci2[4__ffpB212[i2\8__varmap!s8$\i2]5__wit!s5$]i2^4__x1pB012^i2_4__x!#94$_i2`4__x3!s4$`i2a4__p!sP%ai2b4__p!sP%bi2c4__p!sP%c!#4X6!#5u,1J!#;&$S3D!#5U&f2Q3D!#5r,3D!|B%3Ef!#5i$!#9B&f3O3Q1Lf6Q1Of2!sC%f8!#E;712^!s+$_!s+$`!s+$!#AW$b!s+$cf0Q!#O7$eQ1oQ!#O,G!#I;%af`f_f^f]f\!#O/$!#HG%fO2S3F!#I++e!#IE%fO2O2S3GO2S3H!sE,dQ1^fffc!#IK%Xf2f1!#J;$Q3FfR!s{&cO2S3I!#JK$!#Io-fHOOfGQ1|fFQ1~f0Q!#MZ0Q21Q22Q24Q!#M;'eQ3GO4Q27O3fE!#M-%Q!#M%$!s5$S3J!s8$!#Lw+eQ1WfdfcQ1Iff!#Lw0!#Lq&!#Lj&!#Lc&!#L\$S3K!vJ&!vB+!#RK&Q3I!uy,a!v@&b!v@%LO2S3M!sE,`Q1^fcf_!v@&!#MM/!v;$bO2S3NfN!s5&_O2S3O!vB/!#Lw&OOfCQ2<fBQ1~fA!vJ,S3PO4!#V'%c!zM+1Q1NO3S3Qf1fbfcf2f4f?O9i2d7__arith!|L$di2e3z12!s3$ei2f3H!s3&fi2g4cstr!s4$gi2h3HD0!s3$hi2i4LJK!s4%ii2j2RA!vT$ji2k2AB!s2$ki2l2A!#@b$li2m3AU!s?%mi2n2SP!s2$ni2o2AU!s2$oi2p2MI!s2$pi2q2AR!s2$qi2r3LJK!s3$ri2s1!sJ%si2t2HD!s2$t!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!uC%!t|%C!s+$!t4%E!s+$F!s+$G!s+$H!s+$!t^%J!s+$!tu%L!s+$M!s+$N!s+$O!s+$!ul%Q!s+$!uT%S!s+$T!s+$!u~%V!s+$WQ10Q2=!#4/+1!#K{~!#K{&Q2hfTO1!#KzLb!#Kz9nMQ1=fX!#H#$Q2AQ1`!#>Z'RO1S3Sg010FS3T!tD$BQ10!#Jg%0Q2h!s]'P!s],O1O1O3i2u1n!v>$ug010dS3U!u/'BQ2hQ3SO1S3V!#I2'2FQ1]!#Ee%3RO2S3W!tX/XO3!#I?CBQ2FQ2NQ3VQ3XQ2L!#M#$!#8d&hQ2C!sX$1Q1]f0!t'/Y!tv$ZS3Zg011OS3[Q3SQ3W!#IsI3RQ3R!#Is%3RO2O<O<O<Q!#L&2hf`O1Q!#Ku-]Q2C!s;$!tZ+Q2RO3S3\!ubD!ss%3Z!sh&O1!uf<3ZQ3[f`!t9'!#Kj%!s\%2O<Q2QQ2TQ!#Kt'3\Q2XQ2ZQ2VfbO1!#Kg'fb!tn%!#K[%Q2_!v`/]O2!#<f/!s7$!#K]-3]O2S3^Q3]!#<i-]!#K]-3!#K]5Q1JfafbO2!t;/!#Kj$!tY+fb!#:V$`!tR3`!tR3`O2S3aQ3`!tR/`!tR0a!#M15cfd!#>W$!#M-+!#?W/!w7&2Q2`Q2a!#Lg$!#Ko,!s%%iO1S3bO1S3cO1S3dO2S3e!sR'!#LL03!uE$fO3S3gQ2dO3O3S3hQ!#LK$!t42!s`'3eO3S3i!s=&3f!s^$S3jO3S3k!sa83f!tx03bO2S3l!s:'j!sg&mO3S3nO3!tL9!uZ'3dO1S3oO2S3pQ3h!sU+!#NH&!s$%!#NN&!#N/$!s+'nQ11f4O2S3qf2Q!#N?%O4S3rf!sP75O2S3sf5!sP/tf3!s5,O4Q!#Nd%!#Hx;x!#I7O>!#HtC38Q3!x~$!#L|%7O2S3u!#M2,!zw&vO3S3w!#L|awQ!#Lw0x!#J%:8O6S3y!#LuGx!#L@e9O6S3z!u3B2!vJ-wQ!#Qh%!~8,{O3S3|!v?b|!v?2}!tbG!sV-~!#PHg9!xm-7O1S40O2S41!#P[J!t,>g0123S42Q11Q41Q3{O!z@%3!#Q_w:O6S43!vaBvQ2~Q3u!va'44!tT/!|KE!uB%32!uB$S45!xo'8!s$'Q3?Q3C!#Pu$!#Pi$!#P`$pB012^!s+$_!s+$`i2v4__x4!s4$vi2w4__x!#ED$w!s+$a!s+$b!s+$ci2x4__p!sT%x!#8+?]Q1Lf5!#I&%0Q1Jf3f2O2S46!#9C,46!#PZ$47f6!#9:$!s]$8!s]&2!#:p%4f3O2S48!{a-49!sm/9!#:2,f2!#J?$4:!#9{$MQ1Nf6O2S4;!#?-'f7!sq/<!#Qp&<Q1Of6f7O2S4=!sv+5Q1]f6!sW/>!#DC,!s+;!#RA6v!s+$w!#RM4!s+$xf0!t|&fO2!#T>'Q1JfeffO2S4?!tR/@O2Q3Q!sM&4?O2Q2CfhO1fefff3f1f2f4f5f7fBO>!#M#&y3z13!s3$yi2z3H!s3&z!#M:$!#M3&{5cstr!#Lq${!#M:$!#M3$!#M'$O4Q2@f8O6O4Q1pQ1>!s%$!#TG'!#T>$>fZQ!$$_$1Q22Q1=f0Q26!#yP$4AO3S4BO3S4C!#k'&!#fh%!uP$D!#GJ%1Jf^f_!#@Y-O1O!#Q|&ZO2i2|2l!#wh$|O2!tZ?[Q!t8-!t-+2\!t$;!sz%!#W$%c!#W$R!#S\5NQ!#S@3b!#S@,2f1!#S@%3NfNQ!#S+=1|!#S+$!#VPEaQ3L!#VP&A!#VP0!s5$S4E!#VP1aQ1Wf`f_Q1Ifb!#VPN!uo&!$%j/fRfQQ3O!ul,]!#VM%^O!#|-1\Q1^f_f[!v,&!#YA,!#V8%^O2fJ!s2&[O2!$%\2fAf@OOf?Q2<f>Q1~f=!#{U-f0!y&9]!y&53_!xu1!s\6^!{<&2Q4B!#C%$!z|-!uL$!yq$3`!yq9!yi&gQ3KQ3P!tk%!t+-`!t+&4!t+74!t++1Jfdfe!|#5!so,a!so&5!}3&1Q4A!#E&&!sy-5O2S4FQ1IQ4@!#lo$!tm$k!{XSefdfcfb!#_b+!ws&jO2S4G!xX,i!xq&jO2O2S4H!xt/hQ1^fjfg!xt&\!{{$!yh$Q4GfV!sx&gO2S4I!$'+0!yD%OOfKQ1|fJ!|,JiQ4H!|,'I!|,1!s5,!|&,iQ1WfhfgQ1Ifj!|&V!#bu44IQ!#bO3g!#bO,!|X+!#bO$!#bE=2<!#bE$E!{^3!xz$c!xz&7!xz&3!xz,3T!|&$!sE$8!sE&4!sE&S4J!sC$!yE-0O2S4K!#yH%i!x4$!yK$!vA$Ifi!#8@'!vI,k!$9t&!so0;!{1/kfl!{13!zF&q!zFSkfjfifhfgff!zR%!yL&pO2S4L!w2,o!zF&p!zF%MO2S4N!sE,nQ1^fpfm!wQ&b!zI$!{>%4Lf\!s{&mO2S4O!$8;4fROOfQQ1|fP!zIJoQ4M!zI'O!zI1O!zI6oQ1WfnfmQ1Ifp!zIV!v<+!}h'Q4!#7M,k!v:&lO!#7M1jQ1^fmfi!v4&!#k$4lO2S4PfX!s5&iO2!$5h4fNOOfMQ2<fLQ1~fK!$4#712q!s+$r!u,$R!yQ/Q4J!yR'fh!tZ$!z@,Hfh!z@%!zF&9!{8&5!{8&Q1Wfgff!}x,!zU3:!zU/jfk!zU3g012V!x'3j!v:'Q1hfk!v;$!x9%S4QfJO2Q21Q4QfJfJ!sg$4<Q1UfKO2!xO&KfK!}?&=g015b!wO1fn!#6&&RO2S4Sg017JS4TQ14!$80&6O1O1S4UO1S4Vg0184S4WQ4VQ1hg018WS4X!s4%O2O3S4YO2S4ZO2S4[!vH$H!~7$!tD%g019JS4\Q1]flQ1^fo!uG%S4]!sf%2S4^O3i2}1!#J-$}!u/$1Q4R!v'$H!sx$!u6$4\f0!sZ&Q!sZ%~1z!sZ$~Q2J!sN/!sc$!t'&_O2Q4T!s>$SO2S4`g019jS4aQ4Rg01;ZS4bQ4RQ!$2R1=O2S4c!x%,mfn!x%/S4dO1S4eO!#di'CQ4cO1S4f!#]J%4d!v;%g!#a}B4cQ4f!#aI%4fO2Q4eQ2KQ4dO1!#d&I4dQ4d!sh'd!#d&$f2O4Q4g!uM2!{+&>!{+&:!#7]&2S4!#gl%fnfoO2S4iO1S4j!uU0hO1S4k!uU'i!uU%l!uUDhQ4k!tk'kO2Q4j!uU$i!uUMiQ4i!sh'i!uU&5O4Q4l!#fX/rO!si%Jfo!#7D$mO1S4nO!#fi0r!#fi0!uC%mO2S4oO3S4p!#ftEr!#ft'r!#ftEr!tD'!#ft'r!~[$<Q4n!v$$!tu$q!v'KmQ4m!v''mO2O<S4rO<fMO4Q4pQ!$4N'@O2S4s!#gb,Q4s!uh%Vft!#gy-t!s<&!y70B!y7&>!y7$S4tO3S4uO2S4v!sy0vO1S4w!#ha,fsftO2S4x!#g-1!s7$1!#g-,4xO2S4yQ4x!#Sz-x!#g--4y!#g-5tf!tU$zO2S4!#[-$[!#R2+ufvO2S4|!}^/}!tX3}!tX3}O2S4~Q4}!tX/}!tX0~!#j48vfwO2S5!#o--5!s'$!#hv+!x<'!#Wm-!#f?/g01=>S53Q!#fJ/oO1S54O2S55Q3fO3!#h9-g01=gS56!su$!$2b$g01>HS57!sJ$f!s?$!{I+16!s9'NO2S58O4S59O3S5:!t>,54O1S5;O2S5<!t;+55!#iW/5:Q3p!sC+3eQ3jO3S5=!#h$'!#hl6!uN%3fQ2jO3Q!#i;,!#hd+!#h`7!#hV$!#hA,6O2S5>f6!#h2-!#hj13s!sE/S5?!#h`~3y!#_;@41!#e<,uQ32O3S5@!#e+`5@!#e+/Q3z!#dTp5!$YP$5AO2S5B!#b#&5C!t0`!#b6$5B!#dR'!#eV'S5D!t$f33g01>iS5E!w1'v!zL%~g01?LS5F!u^$!#i\$aO2S5GQ14Q1cO1O3S5H!#g3eQ2}Q2~Q3v!uO+I!w[g!#gr&S5J!#guY!t4G!$:8'5K!#kjC!#h/-!vQ/!tL\!x1'Q!x+&2!x+&S5L!w^'!{xALQ2~Q!xQ%5GQ1<O3S5M!tp+!#i3+!#i7P!s+$v!s+$wi304__x6pB013!#<}$!#i5&!#8/;]!$9i%HQ11f4!#hv$1O2S5N!#9Y,5NQ1NO2f7!#FO$!#go&4<f6O3S5O!$cB%3Q1^f6f5!#MO$eO!#fD%!#5g$P!#f[%5O2S5Q!t#&1Nf7O2S5RQ1Of7f9!s`%!sA&!#hw%^f8!s?%S5S!sy%5SQ1_Q!$e@%;O1S5TO2S5UO2O2!#hgC!#hsM30!#hy-!#VP%1f3!#k#$5V!$>3+xfyO2S5W!#hU${O1f3fxfufyfvf4f6f8fOfPfQfUO?!#h[$!#hT$!#hM5315cstr1pB2131!#hS:i325LJK'0!sM$!#R\$!x3%!#Jx-`!#KI'_O3e!sE64Z!sE44[!s5%g01?oS5Xg01@WS5YQ4Sg01ACS5ZQ4V!si$YO3S5[O3S5\g01AnQ4SQ4Y!tX-5\Q4_Q1=eO3g01CXS5]Q1Ufs!#W~Rmfl!#X&0!#Si%rO2S5^!#PA+q!#Q=%r!yD%_O2S5`!sE,pQ1^frfo!vL$2fdf2f1!#UX%5^f!sn&foO2S5a!#i<4fTOOfSQ1|fR!#W~IqQ5_!#W~&Q!#W~0Q!#W~5qQ1WfpfoQ1Ifr!#W~Pr!#[=0fbfaQ5a!up,m!v7&n!su%S!#Sn'4]O2S5c!#`'-!u}&nO2S5dfZ!s5&kO2S5e!#iY4fPOOfOQ2<fNQ1~fM!v4'Q4WQ1C!}W$?!$jz05!$eu6!$kI4?!$t1%O1O1S5f!$f=0O1S5g!s95hQ4XQ1CQ5!#UC$5ig01EAS5jQ5Y!t_$!$9c$5Q36O1S5kO1S5l!sZ$!s?$!sy$2O3!sQ04UO1S5mO1S5n!sQ-f!sQ'YO4S5oQ1hQ1qg01EmS5!{7$!s+@g01FZ!#rl$5qg01GGS5rQ1=fPO2Q5qO4Q!s5%^O2S5s!s8/cO2S5t!sr'q!s<&X!s]&S5u!sP+gO2S5v!tJ1!sV&Q5d!sW+w!s9'bO2!s}3T!sL+xO4!t#+iO2S5y!uQ7!s^'\!s^+z!s8&aO2S5{!sN3V!sN+|!t++eO2S5}!u,:e!v=1`O2S5~!s|3R!s|'60O4!u-$1~!wU=!s\']!s\+1!s8&bO2S6!v24W!sN+3O4S6!tY'fO2S65!t%9Z!sY+6!u?'c!w35S!sL+7!w3-hO2S68!u/?[!s^+9!t+'aO2S6:!sO3U!sO+;!t,+dO2S6<!t#9Y!sV+=!t#&4^!u,5Q!sL+>!w4%O4!$L0&!|P&!s%0xO1S6?O1S6@!}p+2S6A!#3E1O7Q2JQ1EQ1DO1S6B!t;$DQ5iO2S6C!#RK$6Bg01GiS6DQ1UQ2<O2Q6CO3dQ2JQ3@g01HkS6EO2S6FQ!$Vb%1IKS6GQ5iO1Q6E!sR&1EQ23g01JKS6HQ1!t^$IO1S6JQ5rQ6IQ25Q!s?$Q!~F$O4O2S6K!tR&Jg01K7S6L!s{&KO3dg01KhS6MQ1=!~J%MOS6NQ1oQ1q!zG=!s+$6>!vu&_O2S6O!{S%6<Q6=O4Q!xv3qQ6:!wB&P!wh&!#8@'n!#8@%!#;3%O2Q6;O4S6Q!xi+jO2S6R!tF'4Q!z|:Q4!#4B+{Q!zZ%S6SO4S6T!|gC!#4h$S6UQ5tQ5uO4S6VQ!#4B'!zn+!#:E/fp!#kA$S6W!u,$!#4%$S6XQ!#3z2!#3b%Q4LO2S6YQ5|O4S6ZQ!#3D'!|}'f0O2S6[Q!~n'O4fPQ6AfOQ1~fN!#=^,2i331tpB0133Q5XQ5YQ5cQ5[O3Q4^f0O5g01NWS6\!#i#'O3Q5ag01P[S6]Q14Q5mO1S6^Q4WQ6^!#;E,!s%736O1S6_!#:^'6`!s1,aO1S6bQ4XQ6^Q6bO2O3S6cO2S6!}i$eQ!#i35QCS6ffp!tDB!s%~!s%I6a!#=J,6!#=]3!s$sS6hO2S6iO2S6jO!$`U$!#l#%foQ1!#k~06ff0Q6!#G[$!sT+!#ky06ffo!sI&S6k!#kx'!#6s$lQ4afoQ4bfo!#kl2>O2S6m!#kl%4i!#_n,6nO1S6o!#i7-6!y]$p!#`P%6n!xn%q!#foB6mQ6p!#eH%6pO2Q6oQ2KQ6nO!#i7J6nQ6n!sh'n!#i7%3O4Q6q!#kf8?!#eU%;!#kf+6rQ!#iA,2CQ6rO1S6sQ4oO3S6t!u<DrQ6s!tR'sO2Q4nQ4qQ4rO<f6O4Q6t!#jj/s!#jj'pfqO2S6uO1S6v!#jj1s!#jj56uO2S6wO3S6x!#jjEs!#jj'sO1O!#jjBs!tD'!#jj's!#jj%6v!w[$!tu$y!w^KuQ6u!v2'uO2O<S6zO<fNO4Q6x!#jj+AO2S6{!#io-6{O1S6|!#jm$u!#jm-u!#jm6C!x>&?!#jm$6}O3S6~O2S70!s|/70O1S7!$TP+4z!#i22z!#ha+{Q4z!#i#-z!#i#/{!#i#24|O2S7!$Sz,51!t'2!s7$!se%52Q51!#WQ-1!t'/52!#j+8wfxO2S73!}<-74O2S75!#j+;!#gT6g01QaS7!#iU$hO2S77Q55!#hd+3Q11Q77Q3pO3S78!s=4eO3S79!$S#23l!sI,2dO3S7:O3O3S7;!#i4/!#he&S7<!$RH8!$yR%2Q3t!#hO4q!#h@-S7=!$R@-!$R1~!$R16!#hO%!$w^D3:Q3yO7S7>!#d4D!#g2D!#fRh!y6%@O2S7?!#aR%!#f@%!y#$@!#jn$7AO3Q2~Q!#fC'S7B!#eOe7?!su+C!#eOY5JQ3=O7S7D!#dSB5J!$MsC2~Q!#cZ,S7E!#c[d!#cM-S7F!$MEF3!$vp,3E!$M1$S7GQ5Q!#3z&>f5O3S7H!#c?%5!#GT%!~a$I!#cC%S7JQ4;Q1L!s^$Of5!so'KQ1L!s@$Of6Q!#bTO!$LCIS7Lf0Q!#b>-yfzO2S7M!#b>$|!#b>%yfz!#b<%NfOfVO=!#b:@!#b1@!#b$;6fQ6l!#AK'k!#b$2!sE$g01RJ!s4$d!#K5&!sO-6e!s5&5Xg01S0S7N!#G]$S\S7OQ6^!s`$cO3S7PO3S7Qg01TGQ5aQ6^!s>$!t`+7QQ6k!#b0$Q!#b'$t!#b'Rn!#b,2!#]x%sO2S7R!#KS+r!y&&s!xc%SO2S7T!sE,qQ1^fs!$;I$O2fef2f1!$8_$Q7Rf_Q4L!$81-!#^u&OOfTQ1|fS!#ayIrQ7S!#ay&R!#ay0R!#ay5rQ1WfqfpQ1Ifs!#ayNS7U!#MK&!#O<,!#N3-!#Mo6!#a{&\Q6W!#h9%O2Q60O4S7VO4O4S7W!#N'8!#aUB!#JP-5!sD1!s+-!#Jh/7X!#Ip37Y!s95Z!#aZ%7ZO2O3S7[g01V1S7\Q7N!#a/+6_O1S7]!#a#+!sq$!#aR/5AO1S7^!sI-X!sI&6cO4S7_!#aJ$!#S#<!vi%!#UG%Q6j!#Sm&!#UE,6QO4Q6RQ6SO4S7`Q1~Q7WO4S7afP!#YZ3?Q!#YJ/7b!#R?3Q2JQ!#YB'7[O2S7!$~V%6BQ!#Y=$6AO2Q7cO3dQ!#Y,&Q6GQ7[!#Y$-!#Xh4!ud$O4O2S7d!#Xh&Q6L!s^%7d!su$!#X^%Q!#XYJ0Q6[!#Vw%}Q66O4!#UX3qQ6Y!#Va$7e!#Uc&NO2!#U`$7f!#X9'kO2S7g!s~'!#W%,!sn+!sc&O!wJ+!#Vw'7h!#awC!#ZF%S7i!x&'S7j!#ZL,z!#Z;6fq!$GG$S7kO!#Z=&O4S7lQ!#Z3'!t~&1!se/fqO2S7mO2S7nQ63O!#ZV,!#YF14\Q7k!}L-7O4S7o!#XN%QQ7b!$H-$O!#XN-!#XI+7NQ4LQ7PO3Q6jf0O5Q6\!#6p'7UQ!z@$!yy4!#ldH!s82!s>'!|_%pO1S7q!}n5r!s95s!~%'s!~%%tQ7\g01V]S7u!}^&!}V0r!}y0!sA0q!sA,!#ZU%6O1!#Yt%!#JA'O3S7vO4S7w!~90!}N%!wJ&!#]=<!xl+p!sx-2S7x!zo&Q5}Q!#64$O4!~<6!~?%?O1S7yO!~D-z!~DBtO2S7{!~D27bO2Q7{!~D4t!~DBw!~D+|!~D0tO1Q7|!~DZ!v=/6ffqQ6hO2S7}O2S7~!#bZ'!~a,!~7$7gQ7hO4S80!wC,!|J86[!|5+!{d/z!{dAu!{d$!#@%&7!$'o$81Q7xg01WIS82Q1=Q81!xD+!$HF&LO!$Lc-2!sW&gQ4LQ6^!so$g01YQS83!xv06!|o%!#b5&[@Q6jQ4TQ4VQ!$KT%aQ!$KO%a!zG$84O2S85O2S86!v]$!#aB1\hS87Q7}!$2f$88O2S89!#^<0Q6!%0|$!#CR,87f0!sX&:O2Q!sX+!#^@087!sa$a!z~$8;!#^A'6jO2S8<Q4aQ6ig01]HfpQ6hQ4bfp!#^L2?O2S8=!#^L&m!#T6,8>O1S8?!#\--8=O1S8@!#Tp%8>!ux%A!#ZQB8=Q8@!#Y&%8@O2Q8?Q2KQ8>O!#^LJ8>Q8>!sh'>!#^L%4O4S8BQ8A!#^O8@!#Y7%<!#^O+8CQ!#\~,2CQ8CO1S8DQ6wO3S8E!u?DCQ8D!tU'DO2Q6vQ6yQ6zO<f7O4S8FQ8E!#^R/t!#^R'qfrO2S8GO1S8H!#^R1t!#^R58G!v|%I!#^OEt!#^O'tO1O!#^OBt!tA'!#^O't!#^O%8H!w^$G!w^MGQ8G!v/'G!w^&OO4S8JQ8I!#^L+BO2S8KO1S8L!#]Q+!s7%MO2S8NQ2Vf!$I]-fv!zB%O!#^U2D!xD&@!$`m&8PO2S8QO1S8R!t&-Q!sf%S!#^U&|O2S8T!#^X0|!#]5'72Q4|!#^X-|!#]S-7!#]S+S8U!wf&50O2S8VQ!#^['7!~h$W!t1074!sk,5Q74!t1-74!t105!t1-X!#^a+5!%:k-8YO2S8Z!sV$FQ!#QR3zf{O2S8[!#QR$}O1f3fyfzf{!$4h,W!#QRhQ4bQ6hQ!}4%!{\%!x`%8LQ!x;,8OQ8RQ8SQ8TQ8UQ!vK%8WQ8XQ!u<%!#^y%!#^t+!#^7$!#^3+!$={[!#[@$6hO2S8\!$=mG8\!#Y'1!#Xt:Q!$:u'6hO2Q1OQ6h!#V|%f0!v{gO4!#UQ387Q8<!#88%Q8;!#UQ2!sE%85!sE486!s5&5Xg01^mS8]Q6jQ!$8I'84O3S8^O3S8_g01_YQ6jQ8!tN/8_Q8;!#U?/u!#U?Ro!#UA2!#Gh%tO2S8!$7},s!#U?%t!{l%aO!$f3,rQ1^ftfq!#Gk$fff2f1!$5v%8`f`Q7m!$nT0!#U>$OOfUQ1|fT!#U<IsQ8a!#U<&S!#U<0S!#U<5sQ1WfrfqQ1Ift!$87O!#AL$!#AjC!#F/1q!#@`-O2!#B-1S8b!#B18!#U:Q!s>440O1S8cO1O1S8d!#Iu38e!s95f!#J0%8f!#:c$gQ5jQ8]!#Ih&!#T~,!sd$!#J',!sA/d!sA&8!uT$h!#TvH!#FF&89!#F1AQ1~Q!vQ&!#IZ2?Q!#IR/8i!#E{3!#IR/8gO2S8j!#IR2zO2Q8j!#IR28g!#IR@!u^$O4O2S8k!#IR-!s^$8k!#IRW7!#Tp'65Q69!#Wr$!sN0qQ7n!vL&!#M;3!}K$!}0$S8lO2S8m!z:&S8n!#U1'!s?$o!{3'!#S|-wQ5t!#S\&8p!$7lD~!#Ts$8q!x#'S8r!#^=,!{|4o!$D<$n!to%s!|$$5|O4!xX%!u~0U!sb3r!|`2!$<e$!#W<'z!#Tw28s!#Tw+!#W>$O4S8tO4fRQ8ifQQ1~fP!#L988]Q7~Q8^O3Q89!#Tw&!#K-&aCS8uQ4N!zt$S8v!tC$!#Jh-Q1]Q8lQ87Q6ffr!#:w%w!#JA%xO2S8yO2S8z!#Jx&S8{!t'%!#M/,M!#J=%!t2%|!vN%}Q!sP888!sE%~Q8{!#K:%8~O2Q8}g01bjS90Q88Q4M!#8x$!s_+!#N:$NO2Q!t-&91Q83!sw$|!#9K,91Q8~!#:D,v!s5&!#OX%!u}$3S92g01d[S93!v8'!sg,2Q8~!#:4/v!#:4Rp!#:62!#:4%uO2S94!y9,t!{g&u!uF%5!#:4-sQ1^fu!$Km$O2fgf2f1!$I-$Q94faQ5^!%%d2fXfWOOfVQ1|fU!#:4ItQ95!#:4&T!#:40T!#:45tQ1WfsfrQ1Ifu!#:4U!s+;67!{t0!z4$96!#`7'!#3_+!~t$8oQ!~K'!|-;!#:6<?!#:665!sG75Q!$6v+O1S97!#:&398!s959!#:=%99O2O3S9:g01fDS9;Q!#]G+!#:#,!si$!$Jn0b!#]+$!sF&7!#:b87]O2O3O4S9<!#:ZH!w$'8z!vuM!#:Z2!s%%yO1S9=!uj+2S9>!#4L3!#:b/9:O2S9?!#:b18iO2Q9?!#:b29:!#:b@!uf$O4O2S9@!#:b-!s^$9@!#:bV5x!#hT+vQ5z!#8+4!$J|+^!#>8'!s6%`!#8$%!#:K'mO2S9A!s^&!#9T/PQ6<!#94%!#:HD{!#:H$9B!wm'S9C!#<H+!#9d4p!#tY$o!#3P$DO!#CJ&!xF%!t+/7i!sb3s!#D&2!$Dw/!#;\14\Q9D!#hA,;O!$Af&SQ9>!$XF$Q!#_X;8mQ96O3Q8z!#:E%g01g0!#>K,!$12%!#Ee,!#5Y&S9EQ8y!#]m%1JQ6hfrO2S9FQ!#We%1g01hYS9GQ!$[,+!su&!#<z,!#x:$O2S9HQ5UO2S9IQ!sY$Q5_Q8:O2!#N-$!#^R&!t=&^Q9F!$b-&aO2S9JO2!tF+Q!si-f0!sh2g01i9S9KQ9E!s>$g01iZ!s^&5U!$a\$9LO1S9M!st'HQ1]Q1^Q5Ug01j3S9NQ!t{&O2Q9I!t&%1000g01jPS9O!sE'!$5P&!uM$P!#P[+!v1%r!v10!xc-ftO2S9Q!v4%R!se&!$du%9S!$%4/g01k7S9TQ!sN&Q1O!u<&2S9U!#WC%5U!t@&s!t@0t!t@-uO2S9V!t@%W!t@&XO2Q1MQ9X!su$!t@/^S9YQ!sN&Q9L!vF'N!#<2,!${x&!t2-v!xW'Z!ty&N!vV-lDS9[Q!sA'!sz,!u-$u!sz0v!sz-w!sz'\!s_&\!sz'Q9NQ!s<'!so+v!so0w!so-xO2S9]!sr%^!s\,K!xi$]fw!#>X%x!sH%!&L/$!{Z$yO2Q9J!xy$!tP%!yM'!s_%x!s_&y!sH$!s\+z!s\+S9`!yu+!u&$`!yp+G!s3,!uL,O!s;'Q!yh4Q1]fy!t>&z!t>1{!t>-a!xN&b!yh&b!yh0Q9TQ!sI&Q!yX4Q1]fz!t0&{!st%c!t3,|!t3-d!t3&e!y[&e!y[0Q9YQ!sI&!yV2Q1]f{!t0&|!u:1}!t,-f!yY3Q9[Q!s<'!yT1Q1]f|!sx&}!sx1~!sx-g!sb&g!yW0g!yW1Q1]f}!sr&~!sr0p+01@!xy211g01ljS9h!#4V&!#`O&aO2S9i!$p@&!s4$j!sB&9JO!$4H/Q9jg01mRS9kg01mnS9l!st%f1O3pB0000i342HapB0134Q9jQ9k!y+'!sr/!sC$!tX%dO2Q!tM,d!tf,e!tJ4Q9kQ!t@&d!t@,!t:6!sb0!t:,5T!t:/!s4%P!t2<5T!t2@5U!t2211!s%622Q2`g01nRS9m!$CE&<!$C-&i!$B}$9nO3!%+u2!$DB%!$^?4!s%~!s%g;!#Ft2!s$~!s$/2S9o!vl&p!%rL2!s%%5;O1S9qO1S9rO1S9sO2S9t!%1m/!%u$'9qO2S9u!%2=-3p!%1s/!%1u'!xE+9u!xN,3l!sO$!sB+2d!%23$!s7,!t>2rO2S9vO3S9w!tA,2jO3S9x!y359oQ2k!tk+!ug+9v!t+35<O3S9y!sy,79!u<'!u>+!uB%!%3jF5>!$I},3s!&Dc'7O2S9zO!$ImF!%,G[!#j?'S9{!$E>C!%'dG!%%r/!$FzC!s=8g01o>!uHU5M!%qx/O6S9|!%n=H!%pS%!s+$!$JL'7@Q3uO3O3S9}!%,3&0Q!#mq$3vO3!%+b,!%K|$6!|@$!%W%%!%o4&!s_%5MQ37O3Q32O!%0a&!v;[Q!wo-7E!sl]!v9P!v300!v%,3u!%6R%!|r$~!uq;1!sp$UO2S:0O3Q33!u|O!tl?9}!$N{/!srC!$NK[!%4tF!%6y':1Q44O7S:2!w%I!%~x%!%5\&O8S:3!$N^h30i354__x7!s4$!#\p%!s%3!#E;,!%fj$Of2!#D^1Lg01obS:!%Ws%S:5!#G$/6!#Af%5!#BZ04!#Ac+!#F}&f8O!&G%$!#B`'!tK-3O2S:6Q1Of3!tN1!t=-f8!t:%!#IV%!%uG-:!%vl%!t=/9O2f4!t=-!$Pf$!sj&!%5N%!%5$$!tP$9O!%4U+f8O2S:8Q1O!%4W&!tS%f7f8O!%v#D!$PnM!%4>$35f0f8f?p+01Fp+01Gp+01Hf7f>f<f=fCfDf[f\fc!%uO'366__sat9pB2136i377!s6$1!%3E$7i38!s7&!%3}$8i39!s7&2!s7$9i3:!s7&3!s7$:i3;!s7&4!s7$;i3<2!%v3$3<i3=2q!s2%=i3>2H8!s2$>i3?2H7!s2$?i3@2H6!s2$@i3A2H5!s2$Ai3B2H!sz%Bi3C1r!s1$Ci3D1q!s1$Di3E2H!tU%Ei3F2H!tr%Fi3G2H!u7%Gi3H2H!tP%Hi3I1H!s1$IQ87Q9FQ1aO2g020?!s3%!$10+6{!$5$%8G!yF/9O1S::!$13'6|!$'/%:!#a~$:;!$j0C{!s[$!$f|$|O2Q::Q2KQ:9O!$0@J:9Q:9!sh&!tE$<!$jk$S:<Q:;!u8,4v!$3>%rfsO2S:=O1S:>!u1+4w!u1'=!u1%?!%XbCv!s[$!%Ts$wO2Q:>!u1$=!u1M=Q:=!u1'=!u1&9O4S:@Q:?!$5M/v!$5M$4xO1S:A!$5D1v!$5D/4yO3S:B!$5<Ev!$5<'vO1O!$5<Bv!t9'!$5<'vO!$5<$:AQ2K!tj&C!%XQJxQ4x!v\'xO2O<S:DO<fQO4S:EQ:B!$5B+DO2S:FO1S:GQ!$4>'!s7%HO2S:IQ2Vfx!$5B-x!z\%J!$5B2F!$5B%B!$5B&:KO2S:LO1S:M!t&-!s7$NO2S:O!$4:&3O2S:P!$4:03!#5#&!yQ&!sK%QQ73!$4E-3!$4E-:Q!$4E+:R!$5P&WO2S:S!so$!%XW&7M!|v/TO2S:U!tL0:T!tL2!sK%VQ:T!tL-:T!tL0V!tL-W!$5k+8[!t;/XO2S:Y!t#$!$3UB!#=kD5G!#?@&!$2\:9j!$2Dg3O6Q8wg020hfrQ!~[%!|V%!ye%:GQ!y@,:JQ:MQ:OQ:PQ:RQ!wB%:UQ:WQ!up%!$8]6|f}O2S:ZO2S:[Q2C!#Wt$1f3f{f|f}!$8c%QfRfY!$c7i6!~G&!#i=&9EO2Q8zO3g022RS:\!sA-HO2!s4$nQ1Ufx!#xKRrfq!#xO0!#xK%wO2S:]!#k<+!#aR%!#b1$S:^O2S:_!sE,uQ1^fw!$3w$O2fif2f1!%BZ$Q:]fcQ8`!%~K-!#xR&OOfXQ1|fW!#xNIvQ:^!#xN&V!#xN0V!#xN5vQ1WfuftQ1Ifw!%umR!#oU;!#m}$;!$+w+8Q61!#nw4!#q;'7R!#q;07T!#ns%!#q;'nO2S:`!s^&!#pG-7eQ5}!#p#%!$ZRD!%9l%:a!#rv4!#pT4q!$8U$!%{6$:bO2!#rx+!#rn'!s+%8q!sb3t!#q82!$]`/!#rL14\Q:b!$+Z,|!#q8'TQ9>!$g]$R!xi-!&>H$!$O7$0g022nS:cQ4v!#7v&!%J/'sO1O3S:dO2S:eO2Q1!&Xc+!sD'!sq$u!sq%Q:cQ8K!sl&4tO2S:f!s\-Q:cf!$Ld'!$h@'t!t2%g!#FA$!s|7!s;%!sm/Q:c!#:^%CO2S:h!s{&6}O2S:iO2!'9\$!sr9Q1JQ:=!#7:-jO1S:k!t-2f0Q:i!sl%!%lo$!su3U!t\0:kQ!&wU+:l!sT'2S:m!%Mp'!#?>+!&[J':jO2S:n!t\/o!sA%!#B#$pO2S:q!s8&rO2S:rO!&[iC:mQ:qg023ES:s!#?\&!#>q'1g023kS:t!#?g%2CQ1]g024KS:uQ:lQ:oQ!s]7Q!sX1Q:uQ:kQ:n!#BnJjQ:j!#Bn&j!#?z$v!vR'!uv'!sF&!v+-wOB!xn':p!t9Ifsf!%1~%fs!t6%x!sk%rO1Q:r!skJrfr!sk&r!#Dk$!#Da+8KQ:k!x=+8MQ:nO3S:y!$T?CKQ8M!$Q6&MO2!yK$KQ:jO1Q:v!$TD$Q:y!t7,70Q!#Ef,71!#EU%z!t7C70Q7!vj'71O2Q:AQ:CQ:DO<f:O4Q:z!#F~/w!#F~%zO1S:{!#F~1w!#F~0{O3S:|!#F~Ew!#F~'w!#F~Ew!t9'!#F~'w!#F~&{Q2K!tj$!#F{JzQ4z!#F{&z!#Io%RO4Q:|!#Fu+EO2S:}!%3a-:}O1S:~!%4_$y!#Fo-yO!%4_5G!#Fl%C!#Fl&;0O2S;1!sy/;1O!%4Y'f!%x>1f!%x=1fxO2S;2f!%x;,f!%x:/;!%3Z2fyO2S;!%ul$!t0${O2S;4!t30{!t32!sI$5f{!t3-{!t30!$U/,;6!s[&|O2S;7Q!#Gg-:Z!}Z-;8!%5~1!s7$!tE-!s7$S;9Q;8!#Gd,;8!tH09Q!%617}f~O2S;:!t>/;O2S;<!t_/f~!#uT%S;=O2S;>!t^1=!t^3!sK$?Q;=!t^/=!t^0?!v$-!$az&1J!t5$p+01AO2S;!s'$B!%zh>!{S&!%7k0!#n>'!#le'!#ks'3p!&d9&;CO3S;D!#kw%S;E!sl6!#m<$!sE$F!sE4v!#nW+!#m613pO3S;GQ3mO3S;HO!%z9:!tm,uQ;C!td%I!t>&J!sS,;D!sd9!tO4;G!uS&O3S;K!s[/!u5+!s/,J!sv3!#r7'9!#<G$;L!tl,!#oP'!vd&eQ3fO!%|d>!sc,!tt7!%}I8!wI8;I!t09g024nS;M!sx$K!t2'!%~&'dO3!v&&!sA055Q3lO3S;N!uI,!#s\$!u>C!ur/!s/&!&#9$!sc-S;O!uA'O!&i+2!s$;!%=z8!%>$/4!#ro%!~C$PO4!&iV-!#s?1!s1$9z!&$30!%>6r!&`VC!}M%bO2S;Q!&#j+7?Q3uO3S;R!%>OC!t,@;R!&#j1!&bP8;O6S;S!&i-t!#vTE!uf%;R!&bg$;T!$bPG!#lu$!sS+!v;[T!v;1!tAF!&i&+;U!vM~!vM>u!t|I!&ld$!%~<+S;V!tDX3u!&lI0;WQ!&ktI!ups!%Cn+;X!u&BvQ38!sV,!y4Z7?!y4Ov!#|>0!&1_n5mO2S;Y!ut+Z!t$`!#yf$;Y!&1W';Q!t$+[!u&c2~!'B[c!v5G!{jJu!yM0!&p-J!$$o-33!#4E%\Q32!&rR%!#zZ&!&-+0!#yq`!s+$5i3J4__x8!s4$!'5G$!&-:B!#CY%!&oY/6Q4!#FY-4!#FY$S;]f9O2S;^!#GG1!#FY$5!&aS$!#FV+_!#ET&f1Q;_!#Eq-_!#Eq$3Q!#GF$!#IX,5O2S;`!s]&3f5!#IP,5!s[%5V!s[47O2S;a!s[&5f7!s[-7!#G',!sh%3S;!#]Q$!#ym$;O2S;c!#P1'f<!$EY,;O3S;d!t3&!sO$e!u8&1N!&TV$Of:f;!#G{$f!sj+!#{:%!v#,gf9O2f:!#zeQ!#zkO!s+$JpB!&07/!&qP'!#I_$Bp+01CO2S;hO2S;i!#he%EO1f1!#K8$!sH%f7f5f3f2!#hs%:f<fYf^OB!#hu$i3K3z1!#y^$Ki3L3H!s3&Li3M3z!#zh%Mi3N3H!s3&Np!#iQ^!&Xm&!#]/'!#_k$!#]#%!#\|'eQ8Kf7O6Q:eg025!#a&0O6Q4vg027TS;j!#r4%t!%M$$!#Rc+Q4uQ:dO3O2S;kQ!sN$!s9+!$d&$0Q;k!t?+g0283!%Jb$r!sg&6~Q:gO3S;lQ9Qg029\S;mQ9RO1S;nf9!#a64!$JL'V!yd$Q9VQ!'`F%!#h/&!#`$$!sN+QO2S;o!sQ$QQ2C!uW'1S;pO2S;q!{_%!sH+:!s<$rO2g02;8S;sQ;oQ;q!s+$rg02;aS;t!s4$oQ2Jp-0Q;oO2!#_y%!~z%O!#W<-!s4$!#J,$<GS;uQ1O!'N%%;vO!'Nw$!'<E&;wQ9Q!tt$JQ11!u0$Q;p!#^4&!#48,!#_h%!t3-!s1-0!#Y8+!v4$!t''x!#_+,:xO<O<O6!%3P2;lO2S;y!xs+!#S:&CQ;yO1S;zQ:pO3S;{!#[EB;yQ;!#Yy&;z!z;+Q2K!tQ%xO<f0O4Q;{!tQ,:F!%7=&z!~i/|O1S;}!tZ+:H!#Tq&|O2O3S;~!#d;CF!s[$!#bV$HO2Q;}Q2KQ;|O!#\?J;|Q;!$%}&!tE$!$#0%Q;~!%728EQ!#[b$A!%72+<0Q1IQ4|O1S<!vx0<0O1S<2Q72O3S<!#fYC<0Q<2!tZ&<2O2Q<1Q2K!t#$!#^]J|Q4!uD'4!uD'<O4Q<3!#aK/y!#aK$5!tn$4!#aK1y!#aK/8VO3S<5!#aKEy!#aK'y!#aKEy!t9'!{9+y!#aK%<4Q2K!tj&6!uoJ50Q5!|+'50O2O<S<7O<fTO4Q<5!#aQ+GO2S<8!#`V-<8O1S<9!#a;3!x]&H!x]&D!#aA&<:Q1WfvfuQ1I!u%$!xr&;!s{0;O1S<<!s{$f|!#bN-|!#bN6J!t3&F!%p/$<=O3S<>O2S<?!s|0?O1S<@O2Q;4Q;6Q!#`F-;:!#`62:O!#^V1:O2S<AQ;:!#?c-:!#^V-<A!#`6+;?!t',1JQ;!'M'-<B!t;2!s7$!t;/<BO2S<CQ<B!t;-<B!t;0C!#aK7p+01Ap+01!sh$D!tD/EO2S<F!'EZA1!#_x,;H!&YL>p!#Z,$<G!s=1e!s=$!s:1l!$N7$<H!s=&!&Zq%!$T?$7Q59O3S<I!%q^-3p!#ZQ2!sZ%<I!&]#-!t#+J!#Z71!&[+G!#ZH06Q5>O4S<K!#ZA8qf3Q5?O4O4S<L!&Zk~!&Zk4!#Z#-3!$Jg$S<M!#P\`<M!#SN0<N!&ZnJ!#\]pvQ!'?^-!uCZ33!uC2OQ!#\+H!#QrD!#Q:D;X!#PhY!&X@I!v:,S<P!t9,!#Qd\!y^%!yd+{!$QR%S<!#T#'<R!ySBQ!&\_/!#Q20!#Q-b!'B=0!s+$xS<S!#4bB]!&XC30f1O2S<!$9K-<!$9K$!$Is%!sZ%9!sZ&3f!&$B,!'e%$2f!'Ag$5!&}G$1Q;gf7O3S<UQ;aQ!%sx+!$Lk$S<V!#H&+!#Q|$!'AY,f7O2S<W!#Hh$<Wf8O!%tRk!&Wz0!s+$!'Au%S<Xf0Q;b!#9]$!#Np&<Y!$8l-!s<$p+01DO2S<ZO2S<!$8r&FO1f3p+01@f5!sH$!#O8$!#O0$;fZf_O@!xK$d!#Ne$!#N^@i3O5cstr!$IR$Op!#NmEi3P3LL!$Ik$PO4Q;yf0O6Q2JQ1=Q;nO2O!x+$3@g02<eS<\Q1UfRQ;nQ3cO4Q3AO3fHQ9V!#Ea7Q8P!%C<,u!#?q+]Q!$0H&!#Ea,]O1S<^!#xD%tO!|?$_!#EhC]Q<^!#Eh&^O!$/W&Q2K!s,%!$&KGtft!$&K%t!#Eh%1O4Q<_!#J=,}Q1IQ4}O1S<`!#J,+~Q4~O3S<a!#I}C}Q:~!#I}&~O2Q<`Q2K!sw$!#G_J}Q4}!#G_&}!tu&:O4Q<!$NI,:LQ!#GS,:N!#GB%b!tmDLQ:!+0,&:NO2Q<4Q<6Q<7O<f=O4Q<b!#Hk/z!#Hk$73O1S<c!#Hk1z!#Hk/:QO3S<d!#HkEz!#Hk'z!#HkEz!t9'!#Hk'z!#Hk&cQ2K!tj$!vxJ73Q73!sn&73!vx&UO4Q<d!#He+HO2S<e!#Fj/eO1S<f!#He:I!#GX%E!#GX%gO3S<hQ1WfwfvQ1I!t~$3S<iO3S<jO2S<k!t+0kO1S<l!#Hn$!$+X-f}!#Hn6K!t<&G!t<&mO3S<nO2S<o!s|0oO1S<pO!&9w&:Z!#GM':[!}A'E!s@'S<qQ:Z!#8',:Z!#GE/q!#GE+<AQ!#HZ/!$:?-<r!#HZ2r!#HZ2rO2S<sQ<r!#9@-r!t;0s!t;-C!t;+!$%B%!t,/!s9'!t/-!s9&S<t!s0%!t3+!s5$!t50t!#Ii1!#I^'u!y['!$Li5!#Fd$of1!&8k,<v!#FAB!#?RD!#>dI!#@N+!#>ZH!u@'!#dI&!wk$wQ;v!wB+!#<M'!~%-f2O2S<x!#<M%xf1!#<M/!#</'f0p+01Ep+01Df`O!'UC$!#:\Gp!#:SK!s+$PO2Q1kfyQ9WQ1h!':n+2=!&i`%Q9!{&$yQ6]Q!&Pk+N!%u7&N!#9X$zO2S<{O2S<|!|]$HQ1EQ1GO1S<}Q3@Q<}Q!#;;$Uf0!#;:$5rQ1Gg02?MS<~fUf0g02@QS=0Q3cQ4TQ1Cg02ANS=1!$F^+!%1N%fw!%6l$!'9s&=2!#aq$S=3!zS%}!tI%=4n010!s#$2010!%Sm$GQ<~fU!uR'\O2S=5g02B6S=6Q=!'NM%S=7!$Cj%}S=8!%K329ZQ<{!tO$!sB&1Q9Z!xz$HQ!ue3!$OL%0O2S=9!up-!tT%=9Q!u&&!tz4!tP+!%8{$2Q1FO1S=:Q=6!v/0sQ1^fv!%:l$!v/+;O1S=<Q=:!ta8=5!tW55f0!tV=i3Q1lpB013QQ3TQ3@Q3AQ3@!t'/f0Q=7!u<>}Q2JQ<}!tB,TQ<yQ=<!w4%=O2!tl&!s=$3cO4f1O6Q!x|-Q=1Q=;!xW'>g02CS!s7%6!wZ&1NO2g02E<S=?Q9Z!s@%!wz'!%ON$<yO2!x&&S=@Q83!x:+6!vH6TQ=@!vH2!s9$=>!vI:=!%P/%!sn4<|!sn4<|!snAg02E]S=A!u,%!%yG+<zO3S=BO3S=Cg02FBS=DQ<yQ6^!sA$!u?'g02Gm!u;&CQ3cQ=>O5S=E!ts0!s5$Q<}eO3g02IYQ23!{O$!zl$Fg02J:S=Gf{O1Q25!s@%!yS'S=HQ26Q=!zS$Ig02K]f{Q9\Q1hQ9\Q3cQ1hf!$IA'hO2S=JQ3B!#F_8:KQ1WftfsQ!$V?'!y,$KQ1Ifv!#F_0=KO1S=L!#F_%vO2O3S=M!#APB=KQ=L!t\&=L!#F_$vO1Q2K!s,%!#F_Gvfv!#F_%vO!&WD+=M!uK,<8Q1IQ74O1S=N!u++<9Q75O3S=O!#HVC8Q<!$k1&<9O2Q=NQ2K!sw$!#BeJ4Q74!#Be&4!#g@,=O!wB3<:O2S=PQ1IQ5WO1S=Q!w-0PO1S=RQ:SO3S=!+P%C=PQ=!++G&=RO2Q=QQ2K!t#$!#fYJWQ5W!#fY&W!u0&?O4Q=S!#G]/|!#G]%MO1S=T!#G]1|O!%z547MO2S=UO3S=V!#GhE|!#Gh'|!#GhE|!tD'!#Gh'|!#Gh%=T!x%$!tu$!+0,J7!s%$!x+&MO2O<S=XO<fWO4Q=V!#Gn+JO2S=Y!#Ej-=YO1S=Z!#Gn4<nQ1WfyfxQ1I!tj$3S=[O3S=\O2S=]!sj0]O1S=^!sj$p!$eQ$!sC+!s6&!#GZ4M!#GZ%I!#jW&=_O2S=`!t#0`O1S=aO2Q;>Q;@Q;!+Xc$[Q1NQ<E!#FV2E!#Dv+FQ<E!#FK-E!#E</F!#h#5;h!xn,O!&Zf+p!#VQ$!t7&<Y!{N'E!#Vm,=b!s0%!#FV/C!t@/=b!#FV5D!t5%1!#FVFqO4S=c!%x{_!'7r1!%-k22!%-k+!wT%dQ39Q=d!$1pG!t&%=dQ7@O3S=e!sa$e!#cz+!#^pK!v/-!#G0$]f0!%%J%<!%KB$=fQ=fO!$,f$]Q=f!#8r%gQ=g!#G8%!#\;1!#G8$Gp!%#`&E!#G;~O:g02MGQ=FQ!#;F$O2O6g02Mh!s9,Q22!s3$HQ=IO3!%fT'|!$m/Rvfuftfs!$m7+!#Da%{O2S=!%fa%Q9cO!%fC,yQ1^f{!%O+$O2fmf2f1!%g8%=!%zK+xO2S=i!'ah2f^f]OOf\Q1|f[!$l}IzQ9c!$l}&Z!$l}0Z!$l}5z!#3x,{O!%fMm=!$ig/9^O2S=!&L&'8oQ9B!$lY'pO2S=k!$l%2!se%:]!$m?0:_O2Q61!$m?,rO2S=l!$lm85}!$lm$=mQ6RQ7iO4Q!$mj'!t728`!t7+yQ69!$mtH5!sX%7gQ8!t5$n!tb&oO2S=!$oa4t!t\&p!$mS2uQ1^fx!&$%%=qO2O2Q5z!u[-qO2S=r!tT:<!s}&s!s}3x!#6^-O2Q6U!$o0-:a!sV04\Q=q!#K\'t!$o%%!s$%S=ufXQ9>!$tC$V!%k%A!&I/7!s>/!%kA05k!%IW+S=vO1!s$AS=w!%j~%=w!#E$$xg02NIg02O5!%j}5!sx$!%j]+!'70'5l!s<$<zO4S=y!%j`%!u^$!v^&!%}F,!%ib/=z!u}$Q<~fVQ=jQ=6Q=tO1S={O3S=|!}Y,S=}Q!%i{-=!~D$~!#:A$!%i{'9>O2Q=~!%i{2=x!%i{@!u%$O4O2S>0!sx&JQ6L!s^%>0O3dg02OaQ1U!t_'fVQ!#Ki$=jQ=BO3S>1Q3c!#Nv3tO1S>!yF%=|Q1GQ6NQ23g02QPS>3Q1GO2Q25Q!s1$g02R9S>!~kD6!zX3w!%;|/!zf-fyO2S>!#ob$>!+3s$!|q$9AQ:aO4Q!{k3!}u'=i!#3-0!#3}%_!{^+!|Y+sO2S>7!sf&=nQ=!$zA994!sx'6R!}C&!%kzDv!#560!#5+'!}R5vQ1^fy!%xF%>8!tv%!#5-$!#4|1=m!sb3y!~62!#5/0!#3e14\Q>8!%kt,!#51%O4fY!x~&9>!t%'hO2S>9O3S>:fXQ1~O5f0O4!$:3&!%p[%=}O2S>;f1g02RbQ>;O1O;g02THQ=G!#IL$CQ>1Q>2g02V7Q>4!|e%>:!|F$O5O1g02V_f|Q>1Q=jQ3cQ!&M?$>!&M?,9!#]G$S><O2S>=Q=j!sK6!#V$$=jO2!#]t$2Q>=Q=DQ=j!#Sj&Q83!sq'O6g02XGS>>Q11!v>+O1S>?Q><Q9^Q=?Q9^O1O6O6f0O6Q6\O7g02Xd!%&'$v!#Hu%;0!%%z,x!#Ra$S>@Q9]Q=tf=!$A;+wO!$A;0>5O2Q1OQ>5!$A;A]O2S>AQ1OQ9]Q!$A;$wO1O1S>BO2S>C!#Ft$!sH,EQ1NfwO2S>DO2S>EO2Q;sQ>AQ>C!s+$EQ;t!s/$A!$A;%>A!$A;A;wQ9]!t&$JQ11!t`$Q>BQ>D!$@kN!$@S$wO1!s^'!#TfDwf!%>D%fwO2O<S>F!$A18>@O2S>G!#W''!#Rk+>GO1S>HQ>DO3S>!&KfC>GQ>!$?U&>H!#Vl$wO1Q2K!u/%F!&O1$Q>I!#V9,eQ1IQ8YO1S>J!#V9+fQ8ZO3S>K!#V9CeQ<!'u6&<fO2Q>JQ2K!sw$!#Q3I8YQ8Y!sh&8Y!#T/%=O4Q>K!#V93!~3$LQ!#T-,2CQ>LO1S>MQ=UO3S>N!vDDLQ>!#RK&>MO2Q=TQ=WQ=XO<f@O4Q>N!#UN/}!#UN$8[O1S>O!#UN1}!#UN58[O2S>PO3S>Q!#UNE}!#UN'}O!#UND}!tD'!#UN'}!#UN%>O!w>$!tu$R!wAK[Q8[!wA'[!zc%SO<fXO4Q>Q!#UN+KO2S>T!#Sa->TO1S>UO!#v>9L!#TL%H!#u$$>VO3S>WQ1WfzfyQ1I!u+$3S>XO3O2S>!#VQ/>!zJ$Z!#Ue'A!#Ue1A!#Ue6N!t?&J!#Ue&>!wL$\!t#0\O1S>]O2!#TJ+@!#t+4@O!#t+3!}V$^!s0%!#TT/@!#TT->!+^[,<tQ!#Vh';h!t3+;i!t%/!s@$S>_Q;h!#Vk,;h!s{0_!#Vk2<ZO2S>`!t-,!$?}'D!#QV$2S>a!#wg,>b!#X71!s7$!tU/>bO2S>cQ>b!tU->b!tU0cQ!$AC:Ep+01FO2S>d!tD/eO2S>fQ11Q<SQ!$053GO2S>g!$052!%TD$O2S>!v7$!$XB&J!$05&D!$05$H!sR$!$05'^fc!$05N!#TBS4Q>Gf4O6O8!#Px$!#GS$;mQ9^O1Q={O3fvg02ZJS>j!#7u$Q1IQ9]O1Q=t!$sh$!#6k';!#<U'!vw&<<Q;2O3S>k!#6gC;Q<<!#6g&<!#8'$x!#8'$x!#6jJfxf!%Mq%fx!#6g%5O4Q>k!#6g1fIO2S>lQ1IQ:!~G$m!#6n/lO1S>nQ:!~4$o!#6nClQ>!'AV&>nO2S>pQ>mQ2K!t&$!#4XI:TQ:T!sk&:T!u2&>O4Q>!'Dd,<?Q!#7H,<@Q!#7+$!'D2C<?Q<!&dd&<@O2Q>OQ>RQ>SO<fAO4Q>q!#8`/~!#8`$1Jf{f|O2S>rO1S>s!#8i1~!#8i5>rO2S>tO3S>u!#8iE~!#8i'~!#8iE~!tD'!#8i'~!#8i&sQ2KQ!tu%v!w7J>rQ>!%9;%!u,$O<S>wO<fYO4Q>u!#8i+LO2S>!%Sj-Q>xO1S>y!#8i4=_Q1Wf{fzQ1I!tj$3S>z!#8O$!'B]/>{O1S>|!#8O'B!#8O1B!#8O6O!#8O%K!#8O'}O2S>~!t#0~O1S?0!#8O&Q<D!#5q1<D!#5q1<DO2S?1Q<!,,e-<D!#5q-?1!#5q+>_Q!#7=-<!%3p-?2!t;2!s7$!t;/?2O2S?3Q?2!t;-?2!t;03!t;-c!t;+!#8G%!#:i2E!#:i4EO2S?4!s0%!#:i/!#iY/?4!#h?5FO2S?!%i^0!#hB2!#h2-!#fo>=dQ38!#gD,!#f_V!tw$!#fM$3!#f5:I!#8}+!#f5~!t[&>6Q>6O3Q:\!+LR+I!#ou&gQ<i!zV$?6!+LS&!sJ'JQ1Wfxfw!}A$]f{!#Rp,!#NN$?7Q>jQ!&QY$!+?X&!$c/,f{O2S?8O1S?9!#S/+!&5T%f{!%TA$!#^L&?:O4!$%R$!$&3$!tT'g02[gS?;!|`$!t3'!#TK,fzO2S?<O1S?=Q?6O3!|~%!t>0wQ1^fz!&9`$!t>+>g02\FS??Q1=Q2hQ?=O1!sg$!$V6$!v%'?7f0!tf,!%Kf&>lQ?=O3S?@!w&'n!|;'<O2S?AO3!#9uH>pQ?=Q?A!#5TI?<Q?!#<[&?<O2O<S?B!%Gm-<kQ!$_F&!th&<lQ;!ws$C!#9eCkQ<l!#9e&l!#=`$yO1Q2K!s,%!#=`Gyfy!#=`%yO2S?DO<S?E!%iW%?FQ?C!tz,=YQ1IQ:XO1S?G!t~+=ZQ:YO3S?H!#|RCYQ=Z!t~&=ZO2S?IQ?GQ2K!sz$!#=WJXQ:X!#=W&X!#|U+S?JQ?H!vw-oQ!#<9,<pQ>tO3S?!#Q>DoQ<!'Zf&<pO2Q>sQ>vQ>wO<fBO4S?LQ?!#P^,2!&9%%!t~$:ZO1S?M!#=W0!sF+!#=Z'<qO3S?!#PnC!t%,3Z!#z`,!#=UA!sM$!tE-!#=[&!se'2O<Q?M!w;$!t|$O!w>KZQ:!x'':Z!{0%PO<fZO4S?QQ?N!#=a+MO2S?RO1S?S!#;z+!s7%TO2S?U!#=g2>[Q1Wf|f{Q!#6h$@!$/i'?VO1S?W!sm-V!#;K$X!#=j%C!#=j1C!sE%Y!#=m2P!#=m%L!#=m&?!z?$[O1S?\!t,-[!sf%]!#M&2B!x-,!t5%2S?!%%H2!s7$1!#<w-^O2S?_Q?^!#<w-^!#;h/_!#M#;C!tA1DO2S?`O!#~R+Q>a!#NP2a!tO2>aO2S?aQ>a!#NP-a!tO0!,/,3>dO2S?bQ!#P#4!%{9$O2S?c!#?w-d!u~3d!u~3!sx$eQ?d!u~/d!tU0e!u~6>!$%C,S?fO2S?gQ!#@:-H!#@:4H!#@:4HO2S?!|[$H!#@:0H!tP0h!#@:5IO2S?i!|$'!#@@-!%EY1G!%EG,!$i},2g!$k+%!%Ii%!%EY$?j!sf3!$je+g!$jQ,dO3S?k!s^-l!s^&!sg+?l!,0HG3q!'\y,qO4S?m!$j9p!%7GF!,'s&S?n!sVA5BQ38!sV,O7S?o!$kZ;}!srG!%;gP!ups9~!up+p!$gqC38!sV,!$k,Y9~!$k,0?qQ!,-he!%E_$!+I#+?r!su+!&4z&!$gyXQ!|i3!#3Q,1JQ4!,$N-?sO2S?t!}i%f4Q?s!#8u$u!#3[&s!~1$S?v!sI+!~3,!s~11Jf4!t$/wf!sp$!%]%'f2Q?!+V4-?!%\x%!,&{&!sJ%f6O3S?yQ7K!t?'f5!%7Y?!$gJ=f0!#]5$Kp+01Lf7Q2Yf4f8f?fgO9p!#K<+K!s+$Lp!#];x?@Q:\!#Cu&!+q@%!$[f'!$/?'Q!&T=$!v],zO1S?{!#<I$|!#=n%?;!#K3%!sd'!#L1$mQ=[O3S?}O3S?~!#Ix7yQ1^f|!$2@$!#Ix&@0Q!#Is&f0O1Q?~!#5J&!y^$u!#KL-!tI%Q=YfJO3S@1!s6%g02\dS@2Q=YQ=YO2!t_'=!#MO+!$1g$S@3O3S@4!#Jy1!uN&f0!u$&!t`-!#i?$@5!td&S@6!tg'3QS@7!tj%fJ!ss5!sy+!u$%@2Q>TQ>TO2Q?}!tM$!sp/!#vE%2>!w`,!sn2K!w;+!se4!v@+4A!tU<Kf0!tA7>fJQ!u;&0Q:c!y1$!#pW$=!wa%8!t_'0f0Q@5O!%s#6=Y!%r|,@9Q2h!$C<$@:!#GW-=!#X:-@;Q@;!#NYD@9Q@;!%qfJ!#KL$?I!%q,3:wOBQ@:Q@;!#H0@!sh+!%ow0!$EK/>Q!yX%<O2S@=Q!$f#&!u]&2CQ@=O1S@>!#?P$fzO2O3S@!&7xC@=Q@!'G;&@>O2!t#&Q2Kf!%m2Kfzf!%:5%f!%m/&7O4Q@!&7u,>T!#Ti%>!&lP,S@@O1S@!%qA+>!'AN&@@!u5%!&7xC>T!s[$!#aB$UO2Q@AQ2KQ@@!u2KQ@@Q@!#e8&!tE$<!#vk%@!$Sa3>WO2S@CQ!#NN,2CQ@CO1S@D!#NB$@!'IuC@CQ@!'Iu&@DO2Q?MQ?OQ?PO<fCO4Q@E!#Oq2A!#Oq$;:O1S@F!#Oq4A!#Oq0AO3S@G!#OqHA!#Oq-A!#OqHA!tE-!#Oq-A!#Oq%@FQ2K!t|&H!wKJ;:Q;:!st&;:O2O<S@IO<f[O4Q@G!#On+NO2S@J!#dg-@JO1S@K!#eL3Q>}Q1Wf}f|!#Oh%A!#Oh'@L!sg0L!vU$!#Ob$D!#Ob1DO!#fN5Q!#O_%M!#O_&@MO2S@N!s|0NO!%tR'Q<!$o4+<!$o4&>`Q<!$o%-<!$o%/>`!#?K+?aQ!#MN'>e!#N^2e!sZ,fQ>e!#NS-e!sx0f!sx-eQ!#La-GO2S@O!s}&>g!{@'E!sE/P!s0%!#LZ/G!t-/@P!t-+S@QQ?h!yV'!$Nz2nQ11f!v:$!#eeF;\Q38Q;\!#eeGQ!{T&1Q3YQ3Y!#eS&f0!{b$!yW$Y!,aX$pB!#w:}!}r%@8Q@:O3eQ<?!%O&$fJQ<=!%O%,<?!sG$!#AQ%<o!|3$!#AQ,L!$#z+Q!&mt$!#eR+S@R!z8%S!sS+!#A$4zQ1^f}fyO2S@TO2S@U!$91$@VO2S@W!#?O$!#B&'L!|F'VQ>X!#A=&!#>#3=\!#>#+!tK4!sz'Q@Cf0!se/!#fN0!sK&<oQ<nO3S@X!s\'2!s:$oO2Q=[O!#A^/!t96!t0'!t-0!#?n-!tm7!#AP'!t?'@CQ@CO2!ui0!#AO;!sx<Q4A!vl+!sp3!#@A-2hQ!$[y%1S@YQ?{O3S@!'#J&1]Q;!&W?-@[!#X:&zO2S@\!#@CEYQ@[!#?PA!tN%Q;7!#=qI|f!%LD%f|!#7=$]O<Q?{Q@\!#h~JzQ?!%Qk&?!#>]%!#g#,]!#GH'!u}&=^Q;5O3S@^!#f{C]Q=!%01&=!%01%{O1Q2K!s,%!uVH{f!'@%$1f{!#>:%8O4Q@^!#@I,xQ1IQ;8O1S@_!#@9+yQ;9O3S@`!#@1CxQ>!#j/%Q>yO2Q@_Q2K!sw$!#;dJ8Q;8!#;d&8!tu&AO4Q@`!vh-`Q!#>[,=a!#>G%!%1xC=`Q=a!vd'aO2Q@FQ@HQ@IO<fDO4Q@a!#?v2B!#?v%=O1S@b!#?v4B!#?v/;?O3S@c!#?vHB!#?v-B!#?vHB!tE-!#?v-B!#?v&b!w5$!t|$d!w8K=Q;!&WL&;=!{_%eO<f\O4Q@cQ2VQ1R!#>,-1R!#>g5Q?ZQ1Wf~f}!#?i%B!#?i+f!#>k/f!#?i,E!#?i1E!#?i6R!#?i%N!#?i'gO2S@h!s|0h!#?i,1]!sr$!#3e-i!#?11!s7$1!#>:+!s7$S@jQ@i!#?<,@i!#>4/j!#e:3!t7$F!#:K,2!sO$OQ!#>T'!#g%&p!#{H&IO2S@k!t]3k!t]3kO2S@lQ@k!t]/k!t]0l!#fq4p!#|[&JO2S@mO2S@n!tT/!sI&!s'$KO2S@o!vC/p!td3p!td3pO2S@qQ@p!td/p!td0qQ!#kW:!#Z6$O2S@!#M,/sO!$k-0LO!#hc3LO!#hc3!sn$t!s0%!#C//L!t\0!%2h6M!t?$!%U0G!#hZ155O3S@u!%Sy,!&5~$@v!%UW85Q9!,r/:!,1,+j!sK$!sM;<Q@v!%TW5O!#hy?<K!+Ft3!%Tm+3sO4S@w!,0E~!,0EB!,kv'4UO1S@xO2S@yQ38Q!,qi'S@z!#f<<3xQ3zO7S@{!#h\r5I!#fCF!%O8,!%T6Xv!&$10!&,j$S@|!#jy~!#jy7!$rl%v!%{u$@!&%kI2Q38Q!sS+!u{Z@}!u{143O!&&\okO2S@!#mP'A0!t$`!vF%@~!&&\'@y!t$+1!t$C!&{'J!#Oe$!,1a+A2!%V-}!%UzM!,q-+47!%Ui$SA3!#7I-f3!#6o&f1f3!#75+!,+]$!&#Y&SA!&J6/Q1]!#mW/A5!sk+3QA!&#j,QA!&#k$!%Vc%:8!#Ba'f9!sf,f8O3Q1LQ!,/v&!'_t$A!u<&Q4>f7O3!%VF|!,/H'!&Ja$!$M;'!#;A%Op+01PO2SA7O2!#@z%RO1!$Lv$!sC%f9f7!%~9'?fk!,/U&i3R3z1!&x}$Ri3S3H!s3&Sp!#o3~!#o3$@Z!#T`%!#O3$}O1O1SA!#h|'!#Tl&M!$D?%!#Q]$!s;+!#TT4{Q1^f~!'G}&!#nV$A9!#lt&>Q>z!#:y$SA:!#T:1!#UH8Q2C!tf-;fyO2SA<O2SA=!#UU$A>O2SA?Q>XO3SA@Q!$=I1Mf0O3Q!t;'3Qg02];SA!#S_$!#WB'O2SABQABQA@!#US22>!t%&CO!%Q4$>Q1>!y_%SADQABO2Q!su+!sb%A?!#=}$!sm$O2Q>XQAC!sK$=QA!+'3%O1SAEQAEQA?Q@!%4D$=QAD!t#%QAE!s|&1Q1=Q>?Q>?QA>Q@V!#I;%1=!sO&>?O2SAF!sR'1Q4\QA=O!s-$@UO1Q1hQ1h!sE,1!-zP%Q4\!sQ%Q@!#h>&!sD-!sJ+!tT,!}D$zO!s,+A<Q@!$OM&!s{+!sB%O2!#Uy&!sM&!#Mj+!%[}&}O2SAG!x;%H!sH%2H!t6'H!#6=$!#L7,!s9,Q11Q;u!#49'0O3!&%V0QA<QAHQ:s!uH+!s%-^!sz0!s19!#_\$!#N9%g02]!-iw%g02^;Q1^!-e}%!$n]&!-%D$uQA;QAG!#OC&!t?'2!$htC}O1!s^'!#U2D}f!%\G%f}O2O<SAIO<fyfyQ?DOBQ@T!wW,@TO2!#W=->Y!#ZG&!#UF'ZQ;7O3SAJ!#UFCYQ>!$:5&>ZO2!#Yi&2K!s,$@]!'%#%AKQAJ!tA,?RQ1IQ;;O1SAL!tE+?TQ;<O3SA!%B-C?RQ?!uE'?TO2QALQ2K!sw$!#RSJ;Q;;!#RS&;!#Ve%BO4SANQA!%B1,>\Q!#UM,>]!#U9$A!%B%C>\Q>!$nh&>]O2Q@bQ@dQ@eO<fEO4SAPQAO!#Vk2C!#Vk%AO1SAQ!#Vk4C!#Vk0BO3SAR!#VkHC!#Vk-C!#VkHC!tE-!#Vk-C!#Vk%AQ!w;$!t|$S!w>KAQ;!-mY&;!-mY$ATO<f]O4SAUQAR!#of+PO2SAVO1SA!$?g,A!$?g$AX!#V~2@MQ1Wp+01@f~!#W%%C!#W%'AYO1SAZ!sm-!s7$[O2SA\!#W2%F!#W21F!t7%]!#W52S!#W5%O!&0h+A^O1SA_!t,-!s7$`O2SAa!#R8+F!#R84F!#Qa'?5!s6%!#R'/F!#R'-?!&dG+Q@PQ!#S:&Q>!$hg+>!$hg0>hO2SAbQ>!$hg->!$hg/A!%?:,@l!s{,1JQ@!+Er-Ac!#Us1Ac!#TC0!s7$SAdQAc!#CB-c!t;0d!t;-q!t;+p!#W4$!v:3KO!#UL3KO2SAe!s0%!vG0K!t50!$@[,@t!,`3L!&&N06Q!,_P%g!s2$8O4SAfO3!,^]%dO3SAg!#Tb7!sl39!s[&SAh!&_[%!s[6!&'z'AhQ3m!#Uf;!&_{-AgO3!#UqN!#U_04Q3s!&^f9<K!#Us~!#UsB;Y!#U`0AiO7Q!#UAF!#SFE!#PLD!#O?,j!#PAfy!&Sw+!&Ty'Ak!twc!-n'-!#Q5j!'T-%3!&RQ'!s7&v!'SY0!#QHu!}T;A3QA4Q5RQ<UQ;`Q!#O3'1^!-Aa$Q1^f8f7!'KB+!#O@p!$uB,!#O,%Np+01OO2SAl!#O,'Q!#O,&!sC%p+01K!#O0'=fefj!'Jk&p!#Nn~13PO4!w\$=J!we&!#KU$ACO2!s5$!#|O%A8O3g02^_!$}Y/O6Q@Rf0O!#Pi$I!w/$!$<`,!%tH%Q@0!#xR1Q2>!#z^%!s$%eg02`WSAm!#z|&g02a7SAnQ<oO1O6Q@Xg02a\Q1=Q<nO2O6!#{g+=\!th$b:!s6&<nQ=[O4O6Q?~g02bXSAo!t[%!$@Q$4O6Q@5!u'/!tz$!$~y$g02c6!s5$!t3%;!t{&@4!sB%T!uE$!+HF$Am!$?x'AnQ=Y!tw%1g02d1!si3=Y!t5+!$@-$g02dP!s@%!s:%!u#$9!te-!$yE$?6Q?=Q?>O4g02do!s9/!#RA%<jQ1>g02fYSApQ?9Q4K!#Jf$!#}6'!$b?%10Q!sG$!/1H'uQ3U!s9$=!$cT&2Q1OQ?AQ;3O2!#DO+ApQ2CQ1Og02g1!$dw%?B!s}';3Q?EO<Q!$bU$!$`^$!$_U$!$\O$?SQ?UQ?WQ!$[D/?YQ?\Q!$ZP&p!%vh$!#=a2!&BV+<u!s6%!#=T/!&BO0u!#=T+=!#<?$!#n|0!&BK,p!$oq%Aq!#@+2q!#@+2qO2SArQAq!#@+-q!#>u/rQ!#ny:E!tA1F!#rH&!th%?cO2SAs!tO0?!#AU2!sK%tQ?!#AU-?!#AU0!#nl+SAuQA!us1@k!#Bm-vO2SAw!uj1v!uj3!sK$xQAv!uj/v!tA0x!tA-yQAd!&F51!'#8M!&y^$!s2%9uQ3jO!&Et02dQ3fO3SAz!&yl7<!&FN/<!#B&6@QA!sg${!&F@-!sH%A{!&F-$!&zG&!#Aw;!&|Z+!&zK'!&G%-!&zK1A|!sf4!#r\&@u!#C-5A|!#BhM5>f4Q9zO4f2!#Bj$!#C/88Q;PO4!#Bp~?nQ43!#p}=}Q!&xsv!&z29<O6SA}QAi!#r^@!sc9=!/2kI!v=Qp!#rsF!$[|E?qQ!&y5_!&wr<;W!v0;>!v0I!#FkD!#F3a!#xA%8O2SA~!#oN/!#G2e:0!#G2T3=!#FJ-!#FPh35!s+$!&qz0B!&H-+i3T4__p!sL%T!#6fK]Q1LQ?tf8!#7k$?v!'jJ%!#q_$!,yI%f7!&r^,;]f<!sI,!#FB'Q1Jf5!#pB,4O2SB!%Ya%11f2QB0!#8x,B0!#8x$!$_X%!sq%5!%%\%f4f!-d},f!-d|$f?!sP$;cQ;d!sM&;f7O3Q;eQ;fQ1Of9f:O!,y_P!#I5S!&pf6!s+$!&H{%!sD$T!#qg'7Q1NO3SB1!%?l+@rO2SB!-ck$!sJ$1Q@sO3!#Ig%N!/Dc$C!#\l/!#DB$Z!#[a%V!#[a%!#]$%!%-=$!#]'%L!#]'&O1p!$22&!$bP&f5!&qw,=f@fbfgOFp!#J\~!#J\,Q<kf6O6Q?6Q!#H7$I!%-m%4SB3O6O5O6Q<jQB!$Hd&!%/B,!&@^&!#qN%!$HJ+!u|$!#G#$<j!#G#&!&7M%>!s?&@<Q?9Q?:O4!sz$!%B:&ZQ;m!#rF'!%_>'!%/|,!+:8$O2O1SB4Q=6Q@0O1SB5O3SB6fzf0!'Uz$3Qf2!%,m$6!t',Y!t'&!+=?%Q?8!sp%Q=6Q?:O1O3fyQ?7O4g02gSQ1UfZQB4QB5fUf7O6!/`o$QB6O2Q!#iQ$!#g]$!#fT$!#cN$AWQAXQAZQ!#b@/A]QA_Q!#aL&Q>!$wc2>!$wc+?bQ>!$wX->!$wX0!#`G,AtQ!#Ec+f!sx2!s7$!sZ&gQ?f!#EU-f!sx0g!sx-x!sx+!{$$!#II4I!s^,i!s6%!#II/I!t$0iQ!$6E4JO2SB7!$6HG!+3C'!,U_5fO3SB8Q!$wN&!#Ed1!/QS%QAz!#D]&d!'B5'!s8&<G!+58%Q2!+54%!#CH&!#CB'!&bh~!&bhC!-5D$SB9!$0>`B9Q!->U3SB:!&`K~!&`K+!-::D!&`m[!-{8I!$/|'B;!'20J!#aG$!%@+'O!$0[{SB<!$0^N1Jf!/Wy$B=O3SB>!#=G+!'Od$SB?!$0u%B@Q4;Q5OQ:6!&_0$f=!$/D$6O2SBAO!'/v%Q!+,6+Q1JQ:!$/d%O!&^x~cSBBf!-yl%p!$B3%!#_T1L!s>&SBC!#_T'O!#_T&I!sC$!sM+K!%U[%afcfh!-88-!%Cjt!vP'{!#:6/!$w3,!+LN$O2O2!#ZU%3cQ1!ua%!+L%-!s_&~!#VY0@!s`%SBD!%jn'!+H?%012u!#z6,{!#`J'!#6c%>|QAGO3SB!$jtC>{Q>!&|m&>|O2!$#R&2K!$#Y$I!&\C%B!$j|,@JQ1IQ<rO1SB!$S@+@KQ<sO3SB!$jaC@JQ@K!$#g&KO2QBFQ2K!sw$!#y0I<rQ<!%Q@&<!'cV%fCO4QB!/BY,>~Q!#|#,?0!#{k$B!%@jC>~Q?!&}/&?0O2QAQQASQATO<fFO4QBH!#}B2D!#}B$<DO1SBI!#}B4D!#}B/?1O3SBJ!#}BHD!#}B-D!#}BHD!tE-!#}B-D!#}B%BI!w5$D!w5MDQ<!$q1&<D!w5&^O4QB!+%l+fQO2SBK!$SO-BKO!$U35@g!#G1%A!{J$!#G1%D!#}6'B!$m|/BLO1SBMO!$U<&G!#}01G!t16fT!#HJ%P!#},+B!$m|/BNO1SBOO2QAsQ!#_E'AwQ!#^6&!#@}+J!#@}4J!#@['B7!s6%!#@}/J!#@}-B7!#B#,eQ1!#@a?B8Q7:!#@H=!&~,'!#y1$!#@S&!+S22!&,t:!s%~!s%6!-#z~!xc$3e!#`/+!v=/f!#at$!+Q4%!#CO;!&@[,7=!#_,E!#x/D33Q7AO3SBP!+FeO!#@}[:1QB;O7SBQ!#@SH!&A<$!+OX+!#@MWSB!-pu$!s%+OQ!&AI$lO!-P|/4!#?q'!s3'O!/;H$!#?P%]Q!-Qa%!#;E%?w!&wy$O!$CS$!+\H0!#?FCSBS!%Z}$!#wB+!#>O$fafdfiO7p!#>D~Q!+cZ/!#=c%!$s~,!+bx$O2SBTQ2CQ3cO1SBU!u[&eQ1QQ1FQ=6QA9O1O2SBVg02i:SBW!s8%6!t1&!sd%BV!#>G'SBXeQBXg02j^SBY!wU$]QB!/iQ%BZQBDQ=?QBDO1O4g02k:SB!$|6&BDQBZO3O!$Q%$4O1SB\Q1E!s1&]g02lYSB^!$bv%@!uQ/p!&jC$!#@9-B!uW'_!#X\&F!&`l2~Q1^!sQ$!+fr&!&1%$!$w=$B`QB_g02n!&8[$!-#d%!s1&hO!&d7$1!t{%!s-$B\O5SBaf3f2g02obSBb!uO'_!u{$!'Pq$SBc!$O2$!#=$'B_QB`O2SBd!sM'hO2SBeO3SBfQ1LQ9k!s+&9kO2SBgO2SBhO2f1QBbQBfQBhQ8!~M$Be!sh$c!sh&i!sv']Q1N!s:&jO2SBkQ!&0a%!s%%]!-z2%pB0133SBl!ta$cf1O6Q!x2%BkQBig030=SBm!u@%Q1hO3O4O6QBbQ9kQBgQ6\!s2&9kQ6\Q6\O4O4SBnO4O4g030`SBo!t%$_QBdQBaO4eO7g032?SBp!u}%!s+$a!%t<-AY!$k9-!vT&A[Q<uO3SB!%pDCAYQA!%~{&A[O2!ss,Q2K!s0+!#?ZF!sS$!s'$!su%!y{'!%rB&B!-5_2fRO2SBrQ1IQ?!yh$!%[x+2CQBrO1SBtQ?3O3SB!%pwCBrQB!&~@%QBtO2QBsQ2K!t#$!$wdJ2Q?!'FW&?2!u/&GO4QB!#I/,A^Q1IQ>aO1SB!,X$+A`Q?aO3SBw!w5D^QA`!w5'`O2QBvQ2K!sw$!tuJ>aQ>!$ts&>a!tu&JO4QBw!#Fc2H!#Fc$>dO1SBx!#Fc4H!#Fc0bO3SBy!#FcHH!#Fc-HO!#FcGH!tE-!#Fc-H!#Fc&x!v%$!t|$z!v+KdQ>!/%M&>dO2O<SB{O<fbO4QBy!#Fi+UO2SB!'Fb-QB!'Fc6!#Ed%V!#Ed%R!#g00!&uh$!|0&H!#F}+!+'L/B}O1SB~!#F}'K!#F}1!#H06fX!t?&T!#F}+C0!s|/C0O1SC!$u;+@o!#a^1!s7$!|K&E!s7'SC2Q@o!#ai,@o!#Fh-C!-833@rO2SC!+'X+Q1JQB!%^I,SC4!tF2C4!tF2C4O2SC5QC!,Ys-C!,Ys/C5Q!$'1:Mp+0!sP%!tA,6O2SC!'Jd+!sH'!#IY1N!tV1!s9&SC8!s0%!#If/N!t\08!#ce5OO2SC9Q11QB<Q!#X:0R!#X:4Q!s>&SC:!#X:'T!$8h/R!sM+P!#X:%ffhfm!#X:~!#X:'p!#>;$!#jH$!/Lt&!#X&6p!%c~$!sO$A!,KG$C;!#Wo@BL!$N+-!vp&BMQ=bO3SC<!#7\CLQB!&<t&BM!#9t'C!#9t'C!#9tN!$QU$!#9t+CO!&l6+C!%JK2fSO2SC=Q1IQ>bO1SC>!#9t-C=O1SC?Q>cO3SC@!u>CC=QC?!u>&C?O2QC>Q2K!t#$!#4wJbQ>b!#4w&b!u/&HO4QC@!w4-NQ!#7n,BO!#7Z$C!,m#CBNQBO!w,'OO2QBxQBzQB{O<fKO4QCA!#912I!#91$?cO1SCB!#914I!#91/AtO3SCC!#91HI!#91-I!#91HI!tE-!#91-I!#91%CBQ2K!t|$!#>'JcQ?c!#>'&c!w5&cO4QCC!#9'+VO2SC!%Ff-QCD!#9'<W!#7j%S!#9'0!&gV$!{?&I!#9''C!%-{-QC!%-y&p!#yZ$!#9$/L!#9$6Y!t<&U!#9$,!$Wj-QCFO!#8},!'6~+B!#5N'3Q@!'6k-@!'6k/C3!#7J2BCO!$;<,C6!#8W26!sb,7QC!/eD-C6!t$07!#8L5Al!#yn,!%+@0O!#8:4O!ss,9!s6%!#8,/O!t=09!#8,5PO2SCGQ11QBRQ!#Q?&Op+01Sp!#7T'fffifn!#Q?~!#Q?'p!$A=$!#7I$!0_x$CHQ!#Q#6!#N^,p!#7~%p!&C|&@!#Nd,SC!|&$SCJQBWQ!s3$!#QK&CH!y6$J!#7{'SCKeQCKQ!#QF'C;!#NI$CLQC;Q=?QC;O1O4Q!#QA'C;QCLO3O1QB\QB]Q!#Q+'E!#Q+2F!#Q+0G!#9u$SCMQ!#Q+9!uD$!uL&Gp!#7l%!#Q21CNQCMQ!#PZ$Q!#PU'C!uT%M!u2&O!#PU1CMQC!s?$P!sM'hO2SCQO3SCRQ!#P?+!s3$!#P?%CQ!sR$O!sR&S!s`&BjO2SCT!#P4+Bl!t,$O!#Oy,CTQCSQBm!t_%!#Ot,nO4O4QBo!sX$MQCP!#OP&QBp!ts%!uS%O4g033bQ2!&ou/!vr&!%91&^Q1h!vv+SCU!&p7%SCVfefe!sN1!w[,G!w[1H!w['W!wR6E!wR&H!w_$!yx0XO1SCYQCWQBaf0fJ!#?;/!}i&!%R]&]!s-&!tW1H!tW1I!tW'ZO!#\a&CZ!#?g+!sk0!u/-O2Q:4!#@&5!%?3&G!#@&-~Q@PO3SC[!#;{C}QB!'Nn&B~!#@&'G!#@&'G!#@&N!{1$G!#@&+G!#oi,C[!#@&2WO2SC\Q1IQAvO1SC]!#@&/\O1SC^QAxO3SC!'R}CC\QC!%Ir&C^O2QC]Q2K!t#$!#;sIAvQA!'3C%QA!'3D&LO4QC!'R},C0Q1IQ@mO1SC!'R}+C1Q@nO3SC!%H'CC0QC!#=s&C1O2QC`Q2K!sw$!tuJ@mQ@!/Le&@m!tu&OO4QC!%Hf3M!#@m$@oO1SC!%Hf5M!#@m/C2O3SC!%HfIM!#@m-M!#@mHM!tE-!#@m-M!#@m&b!v%$o!v%MoQ@o!v%'o!v%&gO4QCc!08D'!#6|;J!~P&!$2$$!}G%d!~S+e!#9M$!%Hd/Cf!#AM<\!#@7%X!#AM0K!t8&!|b$N!#AM+g!s~0g!#AM,Q!#AM1Q!#AM6^!t<&Z!#AM,!%Ia/C!%Ia/Jp+01P!st%2SC!%I^2C!%I^2CiO2SCjQC!%I^-C!%I^/C!%I^3C:!#@`,!#5R+Rp+01SO2SC!$U1-Cl!tR3l!tR3lO2SCmQCl!tR/l!tR0m!#Sg;Sp+01TO2SCn!#BP;T!#BP4!+yD1!sk+o!s0%!#B]/!+yJ/Co!#B]5!,NW$!$8HHd!$pi,d!$U|%!,E^2d!$W-8!#w++5!#t%%!#s}/2d!s<$!t'-e!#tK6p!$VZ%!$8t8O!$U:8@w!$pj7!$q;25>!$U2~!$p|J!$9S-!$8bF!$P=f!#vAD!#uz-!%F8l!'tt$!'9II!#v}$BP!v=,43!04]X!s+$!%B4]!$7r'5PQ<V!#B;'!02B$!-e\%Q<W!#7I$p!#At+p!#qB%!-f%+!,<p%O2f=!$8/E!%@[X:4!#^`2Wp+01XO2SCqO!#^`&Z!#^`&T!sC$!sM+Vf6f8f<fnfs!$pK/!'o`CU5cstr!,:@$Up!#NJR!#F/-FQCWO2SCr!vf'W!#NK$CU!#ED'!#NR&CYO2SCsQBWQCXO1O6!so&!sb/2CQCsO1SCt!sj2g035IQCVQCWQCtO3eO:Q21QCVfeQ<~feQ;mQCWO1QCYO3O3g036kQ1Uffff!sA$ZO1SCu!#=Z5F!#=Z%Ip!$jB$O!#MX+SCvfJO6!';I%fQ<~ffQCuQC!/Xb$<~fg!$M5$p!#Ho$!#I$0I!#I$0J!yd&1!tR6G!tR&!#On$!tR0O3Q!#G3%Gf!$W$&Gf0Q<~fh!tK,I!tK3J!tK1K!tK>H!tK&!#Hx%!tK1!'a`&Q8u!'&Y'!t?'p!$?;&H!|[%wO2SCx!sM%!s=&SCyO2SCzQ1!-+d5Cd!sp$O2SC{O2SC|!%Ea%}SC!,$=$!'_r,Cw!''w%!sw%~!t@$D0Q!sP7!ta,D1QC!%=D$=QD1O2QD0Q90!uk%Cw!-+P6CxO2Q!t,'2Q83QCw!s6%!-'g&D2QD1!-+P+Cz!s5&!,tP$CxQCyO3SD3Q93!s4&!sb-3QD1!-+K-p+01Q!'DxQ!wr+!y|%p!#Q$&!'GZ,p!#X6&C!wT,PO2SD4!x30O!#P-+P!uh%!-+r-p!#lm$!xU$Pp!$E9$O2!$%I%f2f1f~f}f|QD4f{!t5,MO2SD6fzfyfxfw!'Ft-OOfpQ1|fo!'EdH!to%D!-,6'n!'Eg0n!'Eg4!uI&Wp!$/L'!#G[%P!{0$!'Esh!'7V'9A!'9&4!vS%K!}C3L!}C1!vf&!|x$!si,p+!'q,$D7!'9D1fu!sN&SD8!sS/EO2SD9!'9=3!t],!tI$!t42!tw7!sN+!sR%!sp'=r!tD&:!';H+p!#3%$SD;!v39!u#%y!u#+<!s8&~O2SD!sN->7!sG&>!t$/CO2SD?!uHBIO2SD@!uK0f}O2SDA!u1-o!t,&B!':M$SDCQ!/MxF!--[&SDD!td,@O2SDE!sQ3t!sQ+FO4SDG!sV,DO2SDH!t/9w!s\+I!wV0CdO2SDJ!wE0k!sP&K!wE1FO2SDL!u<?x!t3+M!xc6!,FM-DN!xa2l!s_&O!t@/BO2SDP!t:9v!t:+Q!t:&Ce!sx/:`!sE&R!wN%SO4O4flQ=zfkQ1~f2!-61J!s58!s>1!-lB+SDT!$AJ2SDU!s95V!'J+%DVO2O3SDWQ!-6#-!/YD-!sd$!'J$,!sA/T!sA01`Q7pO1SDX!sI&DXO!-6&$DY!~t$!,@Y&!zR5DGQ!yO+!y7+C|O2Q!xs&DLQ!v`+!xB&!,r]-!1I$+DZO2SD[!w&2O!-5o0DWO2SD!15D%!'Jr'=zO2QD\!'Jr2DW!'Jr@!uS$O4O2SD!0i_%!'Jr$!s^$D]!-5oVDR!z}6L!#6[2M!#6[0N!#6[2DPQDQ!vZ%!{$7QD6!#5w<L!#5w+!#7['QDO!}G1HO2SD^!x16!t72!#4p'J!tk-=!xI&O4SD_!#4RG{!}$+`QD7QD8O4SDaQ!#8X'DMQ6[Q!#7[%!#7N1!#76&!#=z2!~o,bO2SDcO2QD>O4Q!#73'!#4]1!#Dj'K!#>^%!$Oa&O2SD!#^?&O2Q!#6~$SDe!zr$mQD[flQ1~f3!-7H;DJQD@O3QC|!-Jg&!%_f1!#__+QD!tD$!#_]$DfQC{QAF!#gE1!#_F/[!#^0%W!#_F0!#H{&!$^h$!#_F'Dg!$t7-!#Zq&CQDgO1SDhQ@tO3SDi!#cqBDgQDh!#b>%DhO2!s{,!#j:%!s0$!#j:JL!s'$!#j:+L!$%5,Di!#j:2\O2SDjQ1IQC6O1SDk!u>0jO1SDlQC7O3SDm!u>DjQD!&w'&DlO2QDkQ2K!t#$!#e@IC6QC6!#i,&6!u/&!}P$m!w|8f]!wv&Y!#c$+DnQ1IQAlO1SD!/QD/DnO1SD!/QD&Al!#7v$!$BrCDnQD!&u\&DpO2QDoQ2K!t/$!#l`JlQA!v6'!tE$<!+\U%Dq!#ji2R!#ji$A7O1SDr!#ji4RO!'4p4A7!u@%s!#jqHR!#jq-RO1O!#jqER!tM-!#jq-RO!#jq$Dr!v1$7!v1M7QA7!v1'7!v1&lO4QDs!$+`+_O2SD!0;A-QDt!#j9<`!xy&\!}q1Op!#4n$I!t~'!y<&!/PR-QDuO1SDv!#j<'U!#j<1U!#j<6b!t?&^!z:-w!s|0wO1SDx!#j?1T!sw%2SDy!#hk1!s7$1!#hk,DyO2SDzQDy!#hk,Dy!#g8-Dz!#hk4!t/$p+01VO2SD{O!#jN6!u]$WO2SD!&cA-D!0<j2D!0<j2D}O2SD~QD!0<j-D!0<j/D!0<j6C!-GV,SE0O!#jB0X!#jB4XO!#jB3XO2SE1!s0%!#jB/X!tM/E1!#jB5Y!t?%!s%+!'5|Z!'vq145!04k&!,~E+L!s9%!$xi&!'6EZ!'u~']!+>22O!,x?$!sF%!$tm$!s?&!'6s;Xp+01\!v#%!'v&~!%~N$!#>A&DfO2QC|!&P9%!#Pf5Dbp!#^4+SE2!sK$n!#XB%S!#XBU!$ts,p!#XL?!#BH+RO2SE3!tj0Q!#CY+!1qR$E4O!#XB0P!#@b%Rp!$5V$O!#XB%Df2f!z_$!$kb$f~QE3f}!t;,OO2SE5f|f{!#XL2OOfrQ1|fq!#XHLQQE4!#XH&p!#XH0p!#XH8Q!#5j%P!tZ$!#5j/!,e<kDB!#P_8!#H`0N!#H`0!va&O!#Fs+?QDI!#Es4!#GO4NO2SE!#Hm&SE7!tK=p!#Ip-QD>!#Hp0IO2SE!-VO&!#GR-!tG;K!t{-E!#Gr%O4SE9!#HpG|!u$+:!#KD&SE;!#KG+D<Q6[!#Je&!#JX'!sB&D!u[6O!#6]-<O2SE=O2QDFO4!#P>,M!#Hp8L!{4&O!uN,!#Hm+K!uM%!vM$fnQD[fmQ1~f4!,f}5!#c5'R!}qV!}lGp!$:+$!wI'QO2SE?!}O4!xZ&!&4W$E@O2SEA!vJ3!uf$Qp!y%,p+01C!}t'@f~f}QE?f|QE6!}b5frOOfqQ1|fp!}dMPQE@!}d'o!}d1o!}d9P!#@P6Q!#c-U!#PD4!#Os1!y+%E!x^$!#O{'!#NP$SEB!#NS6!'}1?!-hq0!#Z52!s+2!sJ'!/y,&SECO1SED!#Yz,EE!#Z30!s$5SEF!#ZE%EFO2O3SEGg038Rg039>Q!/GP4!sx$!#Z-/8c!-iJ-!tM$!sF'4Q@xO1SEH!#Y@+EC!tF'IQ4XQEHQEI!tF%JO4SEK!#Zc%!vZ$3@Q1=g03:0SELQ1<QDcQD6O3SEMQ2<Q1|!+I%,000SEN!#R_3!#Z1/EGO2SE!$HC%!#Z1'D[O2QEO!#Z12EG!#Z1@!ty$O4O2SEPO!#Z1,!s^$EPO3dg03:]Q!#Z04!#5?4!#4n1!#Xy9E!#6<+O!#Xy,D^Q!#3j&f0!#3i4!{7%Y!vk%QEM!'yQ%D[Q7OQEHQ1<QEJO3O3!s?,>9O3!+L|/1QENg03<DQEMQDZQ2;Q1{Q1h!x,$J!#LF&;O!$hE&1{O2O9O4Q6\QEMQ3@Q2JQ3@!#va&3@Q!x>%E=QE6O3!}{$!+R$$!sA+!#?<1!#7H+QO2SERQD4!s^&!#A+'V!#69UP!#3++p!#A;?!#69+UO2SES!tn0T!#69+U!#69$TO2SEU!sK0S!#69%!#85$!#69+G!#69&!#sY$p+01BQESp+01AQE!+p_%~f}!#A10OOfuQ1|ft!#6ELTQET!#6E&s!#6E0s!#6E8T!#6E%!$PZ$!#6E%UO1O3SEV!#A-mO!{X6P!#A-2Q!#A-0!v`&O!#?1+LQDD!#?~-JO2SEW!t>1!#?r&E?!#?+'X!s9'AO2QDQ!#@j0LO2SEY!u07qQD=!sh&ZQDHQDM!#?U-E7QD?QDFO!+,rFDE!so&[QD9QD<O4Q!#B-'E:!#@@8!$Q^&R!|%/\p!#C/08!uC1KO2SE]!tR:!#vn$SE^!t>0E\!sp%!#E#/D`!#AC8O!#IQ-!#ob$!#AC+!0=s+q!#49$f1!#7j6!#>V$7!#AY-i3V1KpB113Vf1!#3&;!1Zn-2QE5O3SE_Q3A!#MY%1!$#h%ERO2SE!#PA$!+xY$3=oSEaf0!sG'?O2SEbO2SEc!se$!{+$~f0QEQQ4a!s+$bQEQ!#d9>_!#X,%[!#YF0!#{|/Q!#YF'Ed!#|7-!#Th&CQEdO1SEeQCGO3SEf!#]9BEdQEe!#6~%EeO2!s{,!#d9%PO!#d9MP!vr%!#d9'P!$MD,Ef!#d92`O2SEg!su$JQC!,s$-EhO1SEi!uN0gO1SEj!#X/%Eh!#><$!'s8CEgQE!-$D&EjO2QEiQ2KQEh!#^xKEhQE!#gS&!tE$<!+us%Ek!#dQ8a!x6&]!#]=+ElQ1IQCkO1SE!'sM/ElO1SE!'`^&Ck!uL%!'sUCElQE!'sU&EnO2QEmQ2K!t/$!#fwJkQC!0yj&!tE$<!+%%%Eo!#dQ2V!#dQ$CnO1SEp!#dQ4V!#dQ5CnO2SEqO3SEr!#dTHV!#dT-VO!#dTGV!tP-!#dT-V!#dT%Ep!v4$!u/$s!v7KnQC!vy'CnO2O<SEtO<fpO4QEr!#dZ+cO2SE!#cZ/EuO1SEv!#d]:d!y,&`!~=1!#;l/V!~=,!#c_/EwO!$Op+Y!#dZ1Y!#dZ6f!t<&b!t<$SEx!s|%!-%N-QE!-%O%!#dZ,X!sw%2SE!06W2Ez!#bw1EzO2SE{QE!06b-E!06b/E{!#dZ8Yp+01ZO2SE|O2SE}Q!#d]4Zp+01[O2SE!%P2,SF0!td2F0!td2F0O2SF1QF!%l;-F0!td/F1!$P,;!yl$\O!$|n-F2O2SF!$~R+!sH'!#dl1!23f1!s9&SF4!s0%!#dl/!23l/F!'sm6]O2SF!08b<!06xC!s615!&nu$F6!$NI;3Q3qO4!072~!072B!&o%%4!$K2+!06kF!&hhD!&h0D!05gD!-emD!04sD!%_SE!'9r'SF!$NWA;!/[C2!%`,h!&?:@!04w$7HQ!04N$!04=$!#3R$4>O2Q1OQ4>!-dF/!$Mub!&?2<_p+01`O2SF8O!$Mf&b!$Mf&^!sH,!%,C%sftf{!-PD-!,&gtO2SF9!$DB$3@QE!#Cx$TQ1<QD4!sD%:!#E,-Eb!vt$!sS'!#OR'!#n5'0O2SF;!#Dy/p+01QQ4a!s-&b!s-%!#=C'Du!#DR-!#3d%Dv!#3[+QO2O3SF!%,lCDu!s]$!#|n$v!#DA'QO!#DA&!s0$!#DAJQ!tu&!#DA&Q!#?R%MO4QF!%,l3aO2SF=Q1IQClO1SF!%,l/F=O1SF?QCmO3SF!%,lCF=QF!%,l&F?O2QF>Q2K!t#$!#>JJlQC!$#-&C!$#-&VO4QF!%,l,DwQ!#AL,DxQEqO3SF!%,lCDwQD!-`2&DxO2QEpQEsQEt!+3#%F!%,l3W!#Bg$DyO1SF!%,l5W!#Bg/DzO3SF!%,lIW!#B\-W!#B\HW!tE-!#B\-W!#;~$DO<QFBQ2K!u#$!w8JDyQD!':a&Dy!w8&qO4QF!%,o,dO2SF!%+o/FEO1SFF!#BY:e!#AC%a!#AC$FGO3SFH!#B_%Tp!}1%I!u2'!#B_$FI!t/0I!#B_,Z!#B_1Z!#B_6g!tB&c!tB&J!s|%!%af/FK!#B_,E|!#BP2!/rO+E}QE!/rO-E!/rO/E}!#@_2E~O!$#j,F2!#Al22!#?e+3QF!+6%-F!+6%/F3!#Aa;\p!#@6&L!#SJ/!#A^-]!#A^4!2%g+F5!s6%!#AQ/!2%`/F5!#AQ5^O2SFMQ!2$3O!&@=7!&?g$!&@x37;!&[[3!&[WE5!#Aw$!$ikD3!&@<$!#BH}!&8AE!1vB+3>!%|@<<OQ!1|Fwz!$k[F!,arE<N!'-vI!&=6~!$,{,!/,[/!yq&!/+'o!,Fm,!0R@0!#C{gB!&<Y+!|i@!~-,f0O2f5!}u'f!#M{$!1x`1!%}8&B?!&<f%!$l6$1O!%|f$!0RT'Q5RQ!',X$!%}1$!',c'!#E$P!#E-O!s+$!1wk+!#E:1`p+01aO2SFNO!&:m-!sB$!&:o'c!#EL&_!sU$!sC$f2!#EN%tfuf|!+S^~!#E0$O!#EN/\p!#BD$SFP!#EH$!x%&L!sJ+!-$O%FQ!sF&Of2f1!w%'SFRQ;v!sR,!sA$SFS!sR$SFT!sL%QFTQ1O!1~Z$!s8%g03>L!t$%f1n20!#ev&12!s-%!#>%$!&}k&!tb%FR!wC$!2kn$uf0!#p#+!#T,+!$3a$f1O3SFVQ1OQ!s8&O2g03>l!#q|%Y!#q|U!%@:,p!#r3?!#q|+XO2SFW!#gh/W!#q|+X!wU%!sK$Y!sK0V!#iZ%Xp!#rK&O2SFZp+01J!#r#&!$5C-FWp+01D!#r/%!#r<$p!$4T,!#r6+OOfxQ1|fw!#r03SF[Q!#r3:WQFX!%;2&F\f>!#r60>!#r68W!#Ag%!$BO$!#Ag%X!$%U&SF!2{6%!xP$!#r65SF!#46$4!wqE!u0+F\fv!tj1!s5%!t:%SF_!#sMe8!#p95S!#sM2T!#sM0!x1&O2SF!,+U'E8QE^!#pG-MO2SFa!#pA2!t;-p!%+u%Fb!#s]&Fc!t[=!sT&!s$%QD<!#q\0OO2SFd!#q\9P!t+&eQD;QD`O4Q!#r/'EXQDLQDI!#syH?!so&fQD^QE:O4SFgQ!#u@'E[!u46R!#s|+U!~6/!$2Q+!uF%M!uF1NO2SFi!tU:!$h7%Fj!t>0Fh!sp%DO4Q!#wh'EZ!#s|8R!#|F-!-B4$!%7I%Fk!#wx'O4O4ftQ2<fsQ1~f:!|m,p!~3$!u;%!#J_$p!#3S'fcp!#~]Ip!~U+QFkQF`p!~KB!$5&/:!'fl'p!}S%I!zj+FhO2SFlO1SF!#n+-p!#Nk&!#dX$lO2SFnO!'fkBp!#OQ1FDQFmQF!-rUJFlQF!#SJ&FlO2O<SFo!+#b:!#MQ$c!#MQ%_!#jH0!v|%!$#6-!#Mi$p!s9&T!#u_0FpO1SFqQCoO3SF!#nDCFpQFq!tv'qO2!s{,!#XD%!+e>Kp!y&'T!#XD+!+eD&PO4SFsQFr!uv,FE!#uX%D!&N],SFtO1SFu!uG+FF!w}'!,r6$Fv!uGDE!s[$!uG%FO2QFuQ2KQF!,r3KQFtQF!%rs&F!,r6&YO4SFwQFv!x03FHO2SFxQ1IQD|O1SFy!wT0xO1SFz!u;&D!-=S$F!-?/CFxQF!'lB&FzO2QFyQ2K!t/$!#VPJ|QD!&=F&D!-;5&\O4SF|QF{!#YY2Z!#uB%qO1SF}!#YY4Z!#uB6q!uC%~!#YaHZ!#Ya-Z!#YaH!sU-!#Ya/ZO!#u?$F}Q2K!u+$!#]pJqQC!{T'!u6$<O<ftO4SG0QF~!#Ya+gO2SG1O1SG2!#W]+G1!za$G3!#Yd8h!}u&d!#XH$G4!}x+!#>}$!|h&ZO1O3SG5!}{$G6O1SG7!t2-!{m%G8!#Yj%]!#Yj1]!sE%9!#Ym2j!tK&f!#|k+G:O1SG;!t&-:!sc%<!#uQ/!#8h&]!#Wu-SG=O2SG!-sU0G!-sU2!sK%?QG!-sU-G!-sU/G!-sU,G!-sU0!%]X&!0a%-!sM$!,rp/p!#iP'O2SGBO2SGC!td1!-<N2!sK%DQG!-<N-G!&x}/GD!td-E!#3h&8O2SGF!tK/QF!$mg-GGO2SGH!tL1G!tL3!sK$IQG!+'R,QG!+'P/GI!tL-J!#\O2ap+01bO2SGK!wX1L!th+!sH+M!#\U2!+}51!sO+!s0&!#\b/!+};/GN!tb-O!sd,cO2SGPQ!&x/3!#\kD;G!2[1+SGQ!sE33pQ3k!sE+R!#\f=!2[0,F6!&u%~?n!#[^?3}!#[^z!'hFA!'c+I!tDP;S!%FoA!2Z%-uQ@}O3SGS!#wO&GT!&\?YGS!+Q]0GUQA}!'eZc!'cK$!'<4'!sr`@!-oa1!sr':3O8SGV!#\gyB013Ti3W4__p!1l~$W!}#F!~Z$?t!#\z&?v!2VU75!&rB&!-ee+!&r^'3!&r<$A5O2SGW!#4`-W!#]l$!&rp$!#>L&f!1<p-GXf7O3!#{F$f7O2!';r'f6!'c~l!&qC<!s+$Wf0QB1!#]V/!%i5&f!#9M2Y!#^$2e!sM$O2SGZO2Q5V!v2-QG!+KY,O3!#^%$!sV%f7!#<y%hO1!&q-%=f!-NT%ApB!&q,~!&q,,!#Gs$!#Eg$!#CX$!#@P$G2QG3QG7Q!#?$/G9QG;Q!#>7'FLO2SG[!#p&0!'{61!sK&\QF!'{2,QF!'{0/G\!#9',]!#=s0p!#nr$O2SG^Q!#<A-G!+ju,SG_O2SG`!#<A0_!#<A2!sK$aQG!-m1-G_!tX0!+iH+SGb!#<A+F!-j}-GcO2SG!&Td0`O2SGe!#<52`!#<54!sO$f!s0%!#<5/!2s#/G!+CK+SGg!sd,aO2SGh!#<5$!}t'!$r81!-1mD!$/BE!&i%+Gi!#5]C!#7f85J!'+E:4O6SGj!#6^-!sh9F7QGi!$0k$!#5}Ka!#56,OQ3Yf1!w&%<wf!xb,1NQ1]f!$9\-GkO2Q1OQGk!&P@$!#3c?af0Q!#WF$dp!#@i$!s,$!s7$!/kf$@O5pB!%}M{!+?L'EuQ!#WG,EvQ!#W5EQEuQE!$,u&EvO2!#W4%FoO<!~l[G>QG@Q!#H>$GCQGEQ!#F}$GHQGJQ!#EG$GMQGOQ!#D10Q!#D$7GR!s/'Q!#CT7!+n>[!+lx?3>!#BquyQ!#@p>GU!-YFI!+jM,!#>x&!#>vk!#>S=!+j8$?v!/w^%!#>0$7!#:|%2!+i{$GXO2SG!%lz-G!%lz$!&q}$Q?y!#tZ%!'1q-6!sS%4;Q!2mF-f6!#>'E!#=}O!#=k$GYQ5V!+j<$!#<h,!#TO%tO2O1!+jH%!#<k%!$:F-!#<k~4fHfG!0oO-O^Q1oQF^!#q?G4!#q?+!#do2p!#qD:!#jU+YO2SGm!#h7/X!#jE+Y!#9n$nO2SGo!#qd3p!$J`&V!#AH&pp+01K!#q?&!#em-Gmp!%#d0VO2SGqp!$dg0p!#f+5OOfyQ1|fx!#qO1SGrO3SGsQ!#qR:XQGn!#qR&Gt!3id'Q!3iS$!#qI0X!#YO6Y!#YO$uO4O2SGv!uY%w!#p8:!wsH5!ws,Up!wxJ!vR,ZO2SGx!wN0Y!ws,Z!to%yO2!x=4p!$O/&W!wp%p+01L!wm'!#ja,QGxp!%f4$!tA'WO2SGzp!%^60p!wr9OOfzQ1|fy!$iKLYQGy!$iK&x!#tO0x!#v;8Y!wp&!%kn$!#^A0{!$iKDf0!whB6!wh,!#wF$p!wmE!vM,[O2SG|!wF0Z!wh,[!wh%}!wh2Y!wh&[p!#{B&!%]a%!wh'!#oP,QG|p!wp$!#zx$!%bp2p!w`7OOf{Q1|fz!w^MZQG}!w^'!2uS'!2uG2!sO%!wU%!~f$X!wU&[!wU%~!wU=!wH?7!wH,!#{m,p!wM@!wH,\O2SH0!v~0[!wH,!3{1$H1!wH2Z!wH&!%87%!wH+Nf3!wH%!#sw,QH!%iZ%!#5%$!%g?7p!wM5OOf|Q1|f{!wKM[QH1!wK'B!|'1B!|'9[!wT&!~J$!&e#&\O!%%o=!#4dG9!wX,!xV%p!wbE!wX,^O2SH!w61]!wX,!#O9$H3O2SH!%j_0\!w[&!|&%!u3%SH5p+01P!|$'!$,3-H!%rh$!|0&!#xg2p!wh@OOf~Q1|f}!wdM]QH3!#9U&H6f|!wg1|!wg9]!wg&!z#$[!wg&^!|=$H7O4O2SH8O!#4oI!wjfH2QH4Q!vr'5!vr~!vr7H6fD!vT1!s5%!uy3!ud6:!ud,!{R%p!uiE!zP,_O2SH9!z'0^!zP,_!z#%:O!zr5p!$9V&\!#3&+Qf6f!#33$p!#B>+H9p!v^%!xd$!$$87p!v[;OOp!&uN$|f~!zMM^QH:!#33&!3]W'!3]K2!sO%!vB%!|r'!tf$_!#3&6!~zH=!wP,!sx%p!#:h&!w_=!wP,bO2SH;!w-0a!wP,!3^8$H<O2SH!$/30`!wS&bp!ww'O2SH>p+01T!~z'!#8m-H;p+01N!w^&!%FkKp+01D!wV%CQ1!{j$B!wYMaQH<!#3$'?p+01!32f0!s81!wk0a!wk&`p+01_!wk&b!#3-$@!#@tH!wj-<!wj,!weGp+01T!wj,aO2SHA!wE4!wj&!1Ol$HB!|<2_!wg&ap!#82&!|<%Sf8f4p!#Au1HAp+01M!#3t%!w_Lp+01C!wd%B!wd&A!wdM`QHB!|?'G!#450G!w[9`!w[&!~`$^!w[&a!|H1!|#bH;QH=Q!{/'9!#gM$!{/~1!#7=6?fHf1!v-/!s5+!47x$1O2!v5&!{M'!zQ+!#39GA!v8,!$Hv$p!vs+p!vL;!zM,fO2SHC!z'0e!zM,!3me$HD!zM2d!zM&fp!#`6$!zM'X!#33&!#8{,QHCp!#8~0!#`g%!$EtAp!wH1!w4%G!w4&F!zWMeQHD!#3='!x$$E!#3=3E!z`9e!z`&!#bm$!z`&f!#3=$F!#3=H!wh$?!wh,!w^Bp!#NI,!vM'dO2SHG!wF0c!wh,!1xo&!sE/b!we&!u-$a!we,Vf;f7p!#@C2!{>$P!#3<%!$=uP!w[%E!w[&DQ!%p=1!&6N$o!ut,!zYGp!#Lh$!ut'eO2SHH!z<4!ut&e!z^%I!uw2c!uw&ep!#;=&!uw%Wf<f8p!#@V1H!uG$Q!~j&!zOLp+01G!uw%F!uw&EQ!%D\0!ur$!~c%EfLf5O3SHJ!~f,!s8$!~f,5!~f+!#t|$Q!yz'SHK!~iJ!#]S,!uq$!zw%p!#=p&!~}8!w1,jO2SHL!vg0i!w1,!31p$HMO2SHN!sK0h!w4&jp+01!3A$%SH!v8$\!~o'!{@/H!vn$V!tG,gO2SH!w?$!#ZdKp+01L!wD%K!wD&!3Aa2SHQ!~u>iQH!3:D&p+01I!~r4I!~r9i!~r&!v2$!%vu&j!~r%R!~r'SHS!~u=!#eJ&!$O-$!tm:dQHI!#<=&Kf4!#95-!s5+1Z!tg&4!sX%!tg%!x]%!tg&e!#<=-Q1LQHJQHK!ybG!y`WHLQHNQ!xh'Af=p!xh:!x[j9!|y-!x[$!w=?f0!w09g!{+&g!{Q,!%BE$!wD&Nf7!wD/O!+g;&!}k%8!}k+8!s`$!wK&gp!$$p$!wK$i!wK,!sn,Pf9!sn/9!sn+9!sY$Q!yc%!wpQip!zW+p!#=4&!x+8!}1,nO2SHT!~,0m!v#,!1NL$HUO2SHV!sK0l!~R&np+01k!{\'!#H3$fE!#la$!#8,,QH!xV$Z!tG,kO2SH!%6U$p!#SfIp+01P!xu%O!xu&NQ!3S#0!v&WHTQHVQ!u2'!#4^%!u27!t}j!#@EHmQHU!#4N,M!#4N3M!#4N8m!z@&lp+01k!z@&n!#4N$Y!#@BG!z^%Rf;!z^/<O2SH!#3v&!x/$l!t7&kp+01j!t7&m!{Q'!s`,=!{@+=!uN&YO4!{>Qm!uG,p!#9^&!xN8!yu+2!zM$[!zq/21!{>+2!zm&\O2SH]!sK00!{>%22p+01!2`<%SH!#B+$fIfEp!#5S0QH[p!#L+$!{>'oO2SH_p!#KmNp+01T!y?%S!y?&RQ!42Z1H`!v,WH[QH]Q!u5'!{A&!u57!u$j!{AH21QH\!#H`'!%1m$!{D4Q!{D821!z3%2!{Q$o!z3%22!{D%b!#H`H!zS$?!zS+@!xd&!uT$op+01n!s}&1!{2%g03@RSHc!znM!tl&p!#5u&!wv=!zn,5O2SHd!zI04!zn,!-`v$HeO2SHf!sK03!zn&5!{=+O2SH!xr$gfLfHp!#5H0QH!#J2$!xg&!#H^Kp+01W!x_%V!x_&UQ1~fD!#6y5!uuNHdQHfQ!t}'!z^&!t}~!z^I4QHe!#6y,T!z[4T!z[94!z[&3!wR$!y\&5O!%p6EfIQ!yw0!#5^9!vrGp!#@Y$!yn'4O2SHh!yI4!yn&!#J}%iO2SHj!sK02!yn&4p!{p$!yn&!t;$ffKfGp!#<32!tG$`!tG,1O2SH!tp$!wwLp+01V!w|%U!w|&TQ1~fC!#=v6!v&MHhQHjQ!u2,!y{$!u27!t}j!y{I3QHi!y{-S!y{4S!y{9!$\b%22!w'$!y{&4!y{?fE!ys$!yj:!vaGp!#FK$!xI'3O2SHm!yE4!yj&!$AS$Hn!#TA021!yg&!|'$0!tv&+01efJfFp!#Jv0QH!t_$_!tA,0!sS%!w]Lp+01UOOSH!&z$$!we&SQ1~fB!yd1!sH6!x/I2QHn!x/-R!x/4R!x/92!x/&!sk$0!x/&3!x/7fA!'9|&oQH`QH`!t\+!#;|&AO3SHp!#<#1!s;$qQ!#B_'AO2SHr!tQ&A!wR%HbO4SHsO2SHtO2SHuO!%ss$oQH`O2QBbQHpQHug03@l!t<+XfAfZf9!'bZ$HqQHtg03BS!tG+XfAfYf5!sF&rQHsf1f!2x3'!s$%i3X3AR!,/@$Xi3Y3MI!ud$3Y!%&B$!%&@'10121!%&@+3Ii3Z3WM!sS%Z!sSE[3MU!sS%[!sSCf@!+_?$!s2$!sR&1!sR:!w`&!sx'1!sL,12Z!sL12!sLH3!sLH!%#C$!%+9JGrO3SHvQ!$5t<!s-&4f0O!#tFB!$7y'Gtfw!#lG0!s5%!$71%H!t;@!$>e'4e!'Fy$3V!s+$I!s2-V!ug$VQ!%0r%_Q6E!%P#+!%m{+QEc!s@$!t'$~!%ma$!%Pr,F:!s^0!%P_,F;!s^0!zs$Q!%3+,FP!s`%!~A$!vn&3@QFQ!s=&M!&@2$!uC%SHxQ1M!/ng$!sO'S!sO$SHy!sI%QHyQ1M!4[B$!s8%g03D:!%2kC!,2w&!tV%Hx!vV$Y!s+$ZQFV!$QN%SQFUO2!$J9[[QG]Q!$Ti$G`QGbQ!$S?$GeQGgQ!$R%~!$bZ$!%Zu-Hz!$R%YGjQ!4c[/!,Es$!$QJWMf1Q3YO2Q1Lf3!0:'$2O!$^Y+Gkf3!$G+3!$Q45M!$Uf%d!$Q2~!$Q26!tu%!%'?%O3g03DZ!#7?%Z!#3?DHvQH!#32CQ!%3:DQ!%/O5!&'U%!$og+U!%3:0!$F+%!w3$!%37$WQEZO4Q!%/M2!&#T'!3<I'H{!s9'U!%/G%!%09-PO2SH|!sd&!%1F-!sv33!&%'';!%0~%!%2PDH!tP&}!%56&SH~Q!%5+'!%181!v#%!%4^$!s1$V!$X1,I0p+!&&_,!%4p&!%4c1Fe!sx0I0!sR%!%4b0[!%228!&/R&V!t7+!&#0,I!%2/'!&/$+!5/g,Q3T!#]#%U!|6$!t7$1!#ReB!vX<!s+$!&C~7X!y=3Y!y=1Z!y=3FiQFf!x^/RO2SI1!xR9GmO2SI!&ir/GoO2!z#$!sj/TO2!x_:;!z[&YQFjO4SI3Q!yr+!t:3qO2SI4!y7%I5QE]QE!&G|&I6!yoC^!uT&aQFeO4SI7!tk,QO2SI!3>s3D9!t8&9!vt6WQ1^!$Si$!|u+!zl$!uj/SO2SI:!t]:L!t'&;!t'/!+14%E[!zf/H}!z<9!$QQ&Z!tT+!z<-`O4SI<!z?&!$Pf+?!z?-GrO3!#4LD~!#>-%I!#7x$!#c,+U!%^&'!#J9$!$#{%1I!5-S$O3!&Il%~fI!sU$!+Zq+f;!sV$!%zE'EVO3O4Q!#[PI!v3%!x^5I7Q!x2+!wy+Gp!w^,!wQ2I;QI!w1,!vJa!wa3T!wa&W!xu&!wa+SI=!#W7A!{%<!s+$!&Al7W!~@3X!~@1Y!~@4!{j%Q!{Z5!t'%FWO2SI>!~3/FY!vg?E]!vg$SI?!zu-{QEW!zG$!#8E6!~E/!{G+FZO2!~1&Q!#3w1I9QI>!#:]1Ff!|#9!%Lk&Y!z6$!wD0@!#:m'!x[$!%L8+>!#XY6!%NoLFWQFYQ!%Mw%QI@!%MxxQ!%KF4!xw0U!xw3V!xw1!$Xd%O2SIA!#Wa8!z<B!'+96V!tC3W!tC1X!tC,B!#?p'!#8;$!#88<zO2SIC!z?/!tA6!uI+SIDO2SIE!yT?!#A3%SIF!yW-cQE8!x~+!za4!{3-!z%2!w5,p!~D'!%M@%SIG!#6}%!|n5H}QIC!%Nr$!#@_+e!{&9!t&'X!t&+!{&+H!#@Z'!{&$wQ1|fv!#wU;!z}Gp!$Lj$zQIEQI!zs$IQIHQI!z_$!&YO-!$^`$CQFbp!%JS>OO!td-!#w<HVQI!$8[&fu!#Rk0u!#w68V!#9n%!#g_$!#u}%W!#[57<!#[5+!{JE!'$3&IA!zl+]!#=$1I5!x|:!zS&!223$IIO2SIJ!x}6!#FP-!s+&!%TV3SO2SIK!#Gg'^!xa+!ze4!{7/e!tg6T!#E|-S!ze'L!#IO+!}<2FfQI4!|W$!#IP+!#HF'I=!%SB'!z<$vQ1|fuQ1~f<!#vS,IM!z?,!$?4KQGqQIJQI!s>$HQI=QI!ys$!'Dw-!$jh$BQI!s^$!%Qg8OO!td9O3SIN!z?<UQI!$26'tf<O3SIO!zB,!s8&PQ1LQ!#}D0U!#A52p+!&;]&4SIQO2SIRO2SIS!#a?'IMO2QINeQBbQIOQISf>!s1$PQIRf=QBbQHZQIQfIQ1!&oV$!%Ql2f0Q!&;e$Q!%JP'!4\],E!+wy1!sf5!sl&2QG4O3Q!%G7$!u/&Y!sX%!#wg'1!,A7&3QG{O3O4!#ct,1ZQG~O4i3\3AR2pB113\i3]2LL!s2$]i3^4LJK'!s4$!#U#$rfe!t]64AQF!%C;$!%O%'!sG'4A!ti$QE0!uA?!sh$JO!%Il&!$T'&!uH,!uX-X!uX-?!s7$!sj,GuO3O4!%L'$3\!s+$]!s+$!#X'$!|h%>!tT6!%Iy$1f0O!-_F%fe!%J,'!u5$~!u54!sM%2!0M6&IQF!wt@!sV&3f2!t1+g!%WT0!$J^&!u\$]!ul2\!ul-C!s7$!s}04f!sn,!#lj$!sn24g03F@!sg&!}B$]QH7O4!%YL=!t%&5f4!u$+i!u$1!$aS/_!u$'SI!#7s&^O!%YV/ITO1SIUQFMO3SI!/|LCITQI!,o6&IU!v$+^O!%YV&!s0$!%YVJ^!s'$!%YV+^!%Qy%1O4QI!0Ly,2hQ4FO1SIWQ1IQGcO1SIXO!%U,/!sG&!#T5,QGdO3SIZ!uIDWQ3ZQI!/Sl&!-FI<4FQI!/Sd&IYO2O<QIXQ2K!t_$!%T`IGcQG!+61&G!+61&3O4QIZ!xd9!xR%7f!/3,'fk!%Rr+I[!{J$NO1SI\!xD0[O1SI!%:b&F!0=9$I!-F`CI[QI!,k8&I]O2QI\Q2K!t/$!%\[JNQF!0Lo&!tE$<!/G?%I^!%ZC2d!%ZC$GKO1SI_O!%ZC3d!%ZC5GK!u@%`!%ZCHd!%ZC-d!%ZCHd!tM-!%ZC-!2lF$<QI_!xa$K!xaMKQG!+rU&!u6$<O<f~O4QI`!%Yp2!xO%9f8!x[+m!x[-a!&3;-IaO!&3u-f9O2SI!541-QI!542%Vp+01g!%Yo1gO!&4[4!tS0<f;!tS+p!#3h0!$HA/f!#3h+c!tL0cO!&Pd2f!tG%2SI!,1h2I!/&M2IdO2SIeQI!,1s-I!,1s/I!/&M5p!#~=&!%mZ$1!&P^3!y+$iO!%<b-I!,2K2If!t[3fO2SIgQI!,2V-I!,2V/IgQ!&5x:ip!$P\$!%I6-Q!%C:-jO!&5u3jO!%C73jO2SI!u5$jO!%C7/j!tV0!/+06kO!'y_/!%6d22!%Wp1fQ<JO!,j22!&5S>qf4!&5G,!&5S<3!sO14!&5S~!&5SD!u{$34Q3!#B`$!&5^$<!%W`=!3a}G!1?nrA~!%U\f!&4H$A~!4J94!s}C!#uC[3y!#uC03z!&4Ua!&4ON!~,/1JQ3!,^,,!,I%$!3`>$!1;Y%:!,j3&A5!$]9$M!%?8%Q1Lf:!+qw$5!s`$<!%>W]!&3t8:4!#w++nO!%kd$!#3@&m!s;+!#4[+!+04-f3QIiO3!,Gp$:h!,G3$!s[%f4f9f=!#gJ$J!&RQ~!#Ud$!#IM6i3_4jk''!s:$!x=%!$/[&10113Q0102!$+l$}13Qf\fZfR!$0N2O!1;O$\QI0f0O6O5i3`2E!$&d$`pB!$&v>n0112}!t3%01f0!-kK$!sJ%2}OD!#T|'QDd!vE%2O2!,hA+ODi3a3sfE!s5$ai3b4Heqm!s4$bi3c2m!0lZ$ci3d2W!vt%di3e2M!'|c$ei3f3dS!{L$3fi3g9diet_hull!s9$gi3h3dH!w[%hi3i3dH!s@%ii3j3dHa!s3$j!sf%!sY%!sR%!sK%!sD,2p!s2$!|R$!v#&!s+%\ODi3k3sfA!s5$k!s+$ai3l3RA!v'%li3m3SO!%E5$!uR%!$P-+Q5_!2}Q%s!38C%!$jz%!vC/!sz%!s-,!s83!s+$!u[%e!y4-q!y:%fdf0fDfCO!1HG$!$4=HZ!$3IBi3n3jk!z7%n!sS=i3o1!{\$3o!s~$j!s+$k!s+$l!s+$m!s+$!5TF$!sJ%p!u4/!s+$s!s+$!5ZF~!5ZF~!5ZF=i3p2I!t-$3!ul%X!,Ot&2Xi3q3RN!tQ$3qo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition pop_after {R} (c : Z) (k : astate -> bool -> AM R) (st1 : astate) : AM R :=
  let size := size_of_class c in
  let r1 := get_cls st1 c in
  let new_cnt := (c_mapped_user r1 - c_allocated_user r1) / size in
  let total_freed := c_num_freed r1 + new_cnt in
  ensure_free_array st1 c total_freed (fun st2 ok =>
    if negb ok then k st2 false else
    let r2 := get_cls st2 c in
    k (put_cls c (cls_set_allocated_user (c_allocated_user r2 + new_cnt * size) (cls_set_num_freed total_freed r2)) st2) true).

Lemma populate_unfold : forall {R} st c req (k : astate -> bool -> AM R),
  populate_free_array st c req k =
   (let size := size_of_class c in let r := get_cls st c in
    let total_user := c_allocated_user r + req * size in
    if total_user <=? c_mapped_user r then pop_after c k st else
    let ums := rup (total_user - c_mapped_user r) K_USER_MAP in
    if K_FREEARR_OFF <? c_mapped_user r + ums then aundef_ (UCheck 705) (k st false)
    else if UWIN <? c_mapped_user r + ums + 64 then aundef_ (UCheck 706) (k st false)
    else let beg := region_beg st c + c_mapped_user r in
    ev (AMmap beg ums PROT_RW F_FIXED) (fun a =>
      if negb (fixed_answer_ok beg a) then aundef_ UBadAnswer (k st false)
      else if is_err a then k st false
      else pop_after c k (put_cls c (cls_set_mapped_user (c_mapped_user r + ums) r) st))).
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)
Definition tail_ret (L : alayout) (RNG : footprint) (sp : word) (st st1 : astate) (c lo : Z) (m1 : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r1 := get_cls st1 c in let S := size_of_class c in
  let FA := afreearr L c in let RI := aregion_info L c in
  let mu1 := c_mapped_user r1 in let au := c_allocated_user r1 in let nf := c_num_freed r1 in let mfa := c_mapped_free_array r1 in
  let ncnt := (mu1 - au) / S in
  fp_le RNG RNG' /\
  exists mfa' sj',
     (   (4 * (nf + ncnt) <= mfa /\ mfa' = mfa /\ RNG' = RNG)
      \/ (mfa < 4 * (nf + ncnt) /\ mfa' = rup (4 * (nf + ncnt)) K_FREEARR_MAP
          /\ fill_at m' (shad (FA + mfa)) (shlen (mfa' - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (mfa' - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (mfa' - mfa)) /\ fp_bw RNG'))
  /\ 4 * (nf + ncnt) <= mfa' <= K_FREEARR_MAX /\ mfa <= mfa' /\ mfa' mod K_FREEARR_MAP = 0
  /\ u32arr asegs m' (FA + 4 * nf) (fvals au S (Z.to_nat ncnt))
  /\ junk_at m' (FA + 4 * (nf + ncnt)) (mfa' - 4 * (nf + ncnt))
  /\ st2 = put_cls c (mkAClass mu1 (au + ncnt * S) (nf + ncnt) mfa' (c_count r1)) st
  /\ munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp);
            (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
            (al_t L + 2800, al_t L + 3168); (RI + 16, RI + 56); (RI + 68, RI + 69)]%Z m1 m'
  /\ wmono asegs m1 m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
  /\ rw_cells asegs m' (RI + 16)
       [C8 (Z_to_bv 64 (nf + ncnt)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 (au + ncnt * S)); C8 (Z_to_bv 64 0);
        C8 (Z_to_bv 64 mu1); C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m' (RI + 68) [C1 (Z_to_bv 8 0)]
  /\ u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ m3_cells L m'.

Lemma pop_tail_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (rav sp gp tp t0 t1 t2 s0v s1v a6 a7 s2v s3v s4v s5v s6v s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rax s1x s3x s6x a1x a2x a4x a5x : word)
    (F : bvmap 5 word) fc (m1 : amem) (L : alayout) (st st1 : astate) (c lo : Z) (sj : list word) (fj : list byte),
  let r1 := get_cls st1 c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu1 := c_mapped_user r1 in let au := c_allocated_user r1 in let nf := c_num_freed r1 in let mfa := c_mapped_free_array r1 in
  stk asegs m1 lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - POPULATE_STACK ->
  mem_inv asegs m1 -> tp = Z_to_bv 64 ATP ->
  rw_cells asegs m1 (bv_unsigned sp + -64) [C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  m3_cells L m1 ->
  rw_cells asegs m1 (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu1); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m1 (RI + 68) [C1 (Z_to_bv 8 0)] ->
  u64arr asegs m1 (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells asegs m1 (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  azero m1 (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  (forall r', put_cls c r' st1 = put_cls c r' st) -> a_space_beg st1 = al_space_beg L ->
  (* [comment removed for export] *)
  1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu1 -> mu1 <= K_FREEARR_OFF -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  rng RNG (FA + 4 * nf) (mfa - 4 * nf) ->
  AIMG_HI <= al_ctx L ->      (* [comment removed for export] *)
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      tail_ret L RNG sp st st1 c lo m1 st2 RNG' m' ->
      implS asegs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR rav sp gp tp t0' t1' t2' s0v s1v (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2v s3v s4v s5v s6v s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc rav) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG (fun ms' => implS asegs RNG (aembed ATOP (pop_after c k st1)) (epostF Q) ms')
    (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RI) s1x (Z_to_bv 64 AINSTANCE) a1x a2x (Z_to_bv 64 au) a4x a5x a6 a7
             (Z_to_bv 64 RB) s3x (Z_to_bv 64 mu1) (Z_to_bv 64 S) s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x42554) fc None m1 (seg_rom asegs)).
Proof.
  intros until fj. cbv zeta.
  intros ST CEIL LO MI TP FR MC REG EXH STATS LSJ FJ AZF PUTEQ SBE HC MU MUX AUM NF NFA MFA MFAM
         SP1 SP2 SP3 CX0 CX1 T0 T1 TCX SCX TSP RIMG RSTK RCTX RT RRI RFJ CXI TIC KONT. band_lin.   (* [comment removed for export] *)
  box TCX. box SCX. box TSP.
  pose proof MC as MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE).
  unfold AIMG_HI, AINSTANCE, ATP88, ATSD, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  pose proof (size_of_class_pos c ltac:(unfold K_NUM_CLASSES; exact HC)) as [SZ SZ32].
  set (S := size_of_class c) in *.
  set (mu1 := c_mapped_user (get_cls st1 c)) in *. set (au := c_allocated_user (get_cls st1 c)) in *.
  set (nf := c_num_freed (get_cls st1 c)) in *. set (mfa := c_mapped_free_array (get_cls st1 c)) in *.
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (RBE : aregion L c = al_space_beg L + c * 4294967296) by (unfold aregion, K_REGION; change (2^32) with 4294967296; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  rewrite RIE in REG, EXH, RRI |- *. rewrite RBE. rewrite FAE in FJ, AZF, RFJ.
  set (ncnt := (mu1 - au) / S).
  assert (NC : 0 <= ncnt /\ ncnt * S <= mu1 - au /\ S * nf <= au /\ 4 * (nf + ncnt) <= 469762048).
  { subst ncnt. clear -MU MUX SZ NF NFA AUM. Z.div_mod_to_equations. nia. }
  destruct NC as (NC0 & NC1 & NC2 & NC3).
  pose proof (munch_refl [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp)]%Z m1) as MUN.
  pose proof (wmono_refl asegs m1) as WM.
  step.                                                        (* [comment removed for export] *)
  zstep.                                                       (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  setreg 19 (Z_to_bv 64 ncnt) ltac:(subst ncnt; symmetry; apply m_divu_lit; clear -MU MUX SZ; lia).
  zstep. step. step. step.                                     (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  apply evtF_done. unfold pop_after. cbv zeta. fold S. fold mu1 au nf. fold ncnt.
  name_sp sp (-64).
  eapply ensure_spec with (lo := lo) (L := L).
  all: try lazymatch goal with
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- AIMG_HI <= al_ctx _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => rewrite Hsp; eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => rewrite Hsp; clear -LO; lia
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => exact MC
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => rewrite RIE; exact REG
       | |- u64arr _ _ _ _ => exact STATS
       | |- length _ = _ => exact LSJ
       | |- azero _ _ _ => rewrite FAE; exact AZF
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => rewrite Hsp; solve_rng
       | |- rng _ (aregion_info _ _) _ => rewrite RIE; exact RRI
       | |- rng _ _ _ => first [assumption | solve_rng]
       | |- @eq word _ _ => first [reflexivity | exact TP | rewrite ?RIE, ?RBE; reflexivity]
       | |- a_space_beg _ = _ => exact SBE
       | |- boxed _ => assumption
       | |- _ \/ _ => first [ub TCX; exact Y | ub SCX; exact Y | ub TSP; exact Y]
       end.
  all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
            clear KONT; fold mfa; lia).
  (* [comment removed for export] *)
  intros st2 RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' ER.
  unfold ensure_ret, K_FREEARR_MAX, K_FREEARR_MAP in ER. cbv zeta in ER. fold mfa nf au mu1 in ER. rewrite FAE, RIE in ER.
  destruct ER as (FPLE & new & sj' & DISJ & NEWB & NEWM & NEWMOD & MU2 & WM2 & MI2 & ST2 & REG2 & STATS2 & LSJ2 & AZ2 & MC2).
  box DISJ. unname_sp.
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RCTX.
  apply (rng_fp_le _ _ _ _ FPLE) in RT. apply (rng_fp_le _ _ _ _ FPLE) in RRI. apply (rng_fp_le _ _ _ _ FPLE) in RFJ.
  assert (SHF : 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)
                /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) + shlen (new - mfa) <= 0x10007fff8000).
  { rewrite shad_div, shlen_div. unfold ASHOFF. clear -SP1 SP2 HC MFA NF NEWB NEWM. Z.div_mod_to_equations. lia. }
  destruct SHF as [SHF1 SHF2].
  xport FR MU2 WM2 ltac:(clear -SPR CEIL LO SHF1 SHF2 SP1 SP2 HC MFA NF NEWB NEWM T0 T1; lia).
  xport EXH MU2 WM2 ltac:(ub TSP; clear -SPR CEIL LO SHF1 SHF2 SP1 SP2 HC MFA NF NEWB NEWM T0 T1 Y; lia).
  xport FJ MU2 WM2 ltac:(ub TSP; clear -SPR CEIL LO SHF1 SHF2 SP1 SP2 HC MFA NF NEWB NEWM T0 T1 Y; lia).
  clear ST MI STATS LSJ REG AZF.
  pose proof MC2 as MC0. destruct MC0 as (PC2 & RC2 & TI2 & TK2 & T882 & TSD2 & CT2 & ISB2 & IREL2 & ISE2 & IPRE2). unfold ATP88, ATSD in T882, TSD2.
  clear TI TK T88 TSD CT ISB IREL ISE IPRE PC RC.
  (* [comment removed for export] *)
  assert (FALL : junk_at m2 (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf) (4 * ncnt + (new - 4 * nf - 4 * ncnt))).
  { replace (4 * ncnt + (new - 4 * nf - 4 * ncnt)) with (new - 4 * nf) by (clear; lia).
    with_box DISJ ltac:(destruct DX as [(LE & Enew & _ & _)|(LT & Enew & _ & ZNEW & _)];
      [ exists fj; rewrite Enew; exact FJ
      | eexists;
        replace (al_space_beg L + c * 4294967296 + 3758096384 + mfa)
           with (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + Z.of_nat (Z.to_nat (mfa - 4 * nf))) in ZNEW by (clear -MFA NF; lia);
        pose proof (cb_app m2 _ _ _ _ _ FJ ZNEW) as CA;
        replace (Z.to_nat (mfa - 4 * nf) + Z.to_nat (new - mfa))%nat with (Z.to_nat (new - 4 * nf)) in CA by (clear -MFA NF NEWM; lia);
        exact CA ]). }
  destruct (junk_split m2 _ _ _ FALL ltac:(clear -NC0; lia) ltac:(clear -NEWB; lia)) as [[bsw FW] JR]. clear FALL.
  pose proof (u8arr_of_rw_cells asegs m2 _ _ _ FW) as U8.
  assert (LBS : length bsw = (4 * Z.to_nat ncnt)%nat).
  { destruct FW as [[WF _] _]. cbn in WF. clear -WF NC0. lia. }
  destruct (u32arr_of_u8arr asegs m2 _ bsw (Z.to_nat ncnt) U8 LBS) as (ws & LWS & _ & AR). clear U8 FW LBS bsw.
  cbn [negb]. 
  replace (ret_pc (Z_to_bv 64 271732)) with (Z_to_bv 64 271732 : word) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  iprefix.
  step. if_lit.                                                (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ ?P _ =>
  assert (FIN : forall m3 (s1y a0y a1y a2y a4y a5y : word),
    munch [(al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf, al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt)]%Z m2 m3 ->
    wmono asegs m2 m3 -> mem_inv asegs m3 ->
    u32arr asegs m3 (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf) (fvals au S (Z.to_nat ncnt)) ->
    evtF asegs RNG' P
      (MS (mkR (Z_to_bv 64 0x42574) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0' t1' t2'
               (Z_to_bv 64 (al_space_beg L + 137438953472 + c * 128)) s1y a0y a1y a2y (Z_to_bv 64 au) a4y a5y a6' a7'
               (Z_to_bv 64 (al_space_beg L + c * 4294967296)) (Z_to_bv 64 ncnt) (Z_to_bv 64 (mu1 - au)) (Z_to_bv 64 S)
               s6x s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 0x425bc) fc None m3 (seg_rom asegs)))
  end.
  { intros m3 s1y a0y a1y a2y a4y a5y MU3x WM3 MI3 AR3.
    xport FR MU3x WM3 ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0; lia).
    xport EXH MU3x WM3 ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0; lia).
    xport REG2 MU3x WM3 ltac:(clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0; lia).
    xport STATS2 MU3x WM3 ltac:(rewrite LSJ2; ub TSP; clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0 T0 T1 Y; lia).
    pose proof (stk_transport_disjoint asegs _ m2 m3 _ _ ST2 MU3x WM3 ltac:(cbn [disjoint_from]; clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0; lia)) as ST3.
    clear ST2.
    assert (MU3 : munch [(al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf, al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt);
                         (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56);
                         (al_space_beg L + 137438953472 + c * 128 + 68, al_space_beg L + 137438953472 + c * 128 + 69)]%Z m2 m3).
    { eapply munch_weaken; [| exact MU3x]. unfold sub_fp; cbn [outside]; clear -NEWB NC0; intros x Hx; lia. }
    clear MU3x.
    step.                                                      (* [comment removed for export] *)
    zstep.                                                     (* [comment removed for export] *)
    step.                                                      (* [comment removed for export] *)
    zstep. zstep.                                              (* [comment removed for export] *)
    snapshot [(al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56);
              (al_space_beg L + 137438953472 + c * 128 + 68, al_space_beg L + 137438953472 + c * 128 + 69)]%Z MUf WMf.
    box STATS2. box AR3.
    step. step.                                                (* [comment removed for export] *)
    step. if_cases K3; zify_cond K3. { exfalso. clear -K3 NC1 NC0 MU MUX SZ. rewrite ?unsigned_lit in K3 by lia. lia. }   (* [comment removed for export] *)
    step. step. step. if_lit.                                  (* [comment removed for export] *)
    step.                                                      (* [comment removed for export] *)
    step. step.                                                (* [comment removed for export] *)
    do 10 step.                                                (* [comment removed for export] *)
    carry STATS2 MUf WMf ltac:(rewrite LSJ2; ub TSP; clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y; lia).
    carry AR3 MUf WMf ltac:(rewrite fvals_length; clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM NC0; lia).
    lazymatch goal with FRM : rw_cells asegs ?mm (bv_unsigned sp + -64) _, STK : stk asegs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp) end.
    (* [comment removed for export] *)
    rename MU3 into MU24. clear MUf. rename WM3 into WM24. clear WMf.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m4 _) =>
    assert (MU14 : munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp);
            (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf, al_space_beg L + c * 4294967296 + 3758096384 + new);
            (shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa), shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) + shlen (new - mfa));
            (al_t L + 2800, al_t L + 3168);
            (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56);
            (al_space_beg L + 137438953472 + c * 128 + 68, al_space_beg L + 137438953472 + c * 128 + 69)]%Z m1 m4);
    [ eapply munch_trans; [eapply munch_weaken; [| exact MU2] | eapply munch_weaken; [| exact MU24]]; unfold sub_fp; cbn [outside]; clear -NEWB NC0 MFA NF; intros x Hx; lia |]
    end.
    pose proof (wmono_trans _ _ _ _ WM2 WM24) as WM14.
    assert (W24OK : Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv))
       [(al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf, al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt);
        (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56);
        (al_space_beg L + 137438953472 + c * 128 + 68, al_space_beg L + 137438953472 + c * 128 + 69)]%Z).
    { ub SCX. unfold AIMG_HI, AIMG_LO. do 3 (apply Forall_cons; [cbn [fst snd]; clear -CEIL LO CX0 CX1 SP1 SP2 HC MFA NF NEWB NC0 Y; lia |]). apply Forall_nil. }
    (* [comment removed for export] *)
    assert (ST2EQ : put_cls c (cls_set_allocated_user (c_allocated_user (get_cls st2 c) + ncnt * S) (cls_set_num_freed (nf + ncnt) (get_cls st2 c))) st2
                    = put_cls c (mkAClass mu1 (au + ncnt * S) (nf + ncnt) new (c_count (get_cls st1 c))) st).
    { with_box DISJ ltac:(destruct DX as [(LE & Enew & Est2 & _)|(LT & Enew & Est2 & _)]; rewrite Est2;
        [ rewrite PUTEQ, aclass_eta1, Enew; reflexivity
        | rewrite get_cls_put_cls_eq, put_cls_put_cls, PUTEQ, aclass_eta2; reflexivity ]). }
    apply evtF_done. rewrite ST2EQ. eapply KONT.
    unfold tail_ret, K_FREEARR_MAX, K_FREEARR_MAP. cbv zeta. fold S mu1 au nf mfa. fold ncnt. rewrite FAE, RIE.
    split; [exact FPLE|]. exists new, sj'.
    split. { with_box DISJ ltac:(destruct DX as [(LE & Enew & _ & Erng)|(LT & Enew & _ & _ & FILL & GR1 & GR2 & BW)];
             [ left; split; [exact LE| split; [exact Enew| exact Erng]]
             | right; split; [exact LT|]; split; [exact Enew|]; split; [| split; [exact GR1| split; [exact GR2| exact BW]]];
               eapply fill_frame; [exact FILL | exact MU24 | exact WM24 |];
               intros _; cbn [disjoint_from]; clear -SHF1 SHF2 SP1 SP2 HC NF MFA; lia ]). }
    split; [exact NEWB|]. split; [exact NEWM|]. split; [exact NEWMOD|].
    split; [exact AR3|].
    split. { replace (al_space_beg L + c * 4294967296 + 3758096384 + 4 * (nf + ncnt)) with (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt) by (clear; lia).
             replace (new - 4 * (nf + ncnt)) with (new - 4 * nf - 4 * ncnt) by (clear; lia).
             eapply junk_frame; [exact JR | exact MU24 | exact WM24 |]. intros _; cbn [disjoint_from]; clear -SP1 SP2 HC NF MFA NEWB NC0; lia. }
    split; [reflexivity|].
    split; [exact MU14|]. split; [exact WM14|]. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [assumption|]. split; [exact STATS2|]. split; [exact LSJ2|].
    split. { eapply azero_frame; [exact AZ2 | exact MU24 | exact WM24 |]. intros _; cbn [disjoint_from].
             assert (SHT : 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + new)
                        /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + new) + shlen (536870912 - new) <= 0x10007fff8000).
             { rewrite shad_div, shlen_div. unfold ASHOFF. clear -SP1 SP2 HC MFA NF NEWB NEWM. Z.div_mod_to_equations. lia. }
             clear -SHT SP1 SP2 HC NF MFA. lia. }
    eapply m3_cells_frame; [exact MC2 | exact MU24 | exact WM24 | exact W24OK]. }
  (* [comment removed for export] *)
  step. if_cases K2; zify_cond K2.                            (* [comment removed for export] *)
  { assert (NC00 : ncnt = 0) by (subst ncnt; rewrite ?unsigned_lit in K2 by (clear -MU MUX SZ; lia); apply Z.div_small; clear -K2 MU; lia).
    rewrite NC00 in FIN |- *.
    eapply FIN; [ | apply wmono_refl | exact MI2 |].
    - replace (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * 0) with (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf) by (clear; lia). apply munch_refl.
    - apply u32arr_nil; clear -SP1 SP2 HC NF MFA; lia. }
  assert (NCP : 0 < ncnt) by (subst ncnt; rewrite ?unsigned_lit in K2 by (clear -MU MUX SZ; lia); apply Z.div_str_pos; clear -K2 SZ; lia).
  step. step. zstep. zstep. zstep. zstep. step.                (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 (al_space_beg L + c * 4294967296 + 3758096384 + 4 * nf + 4 * ncnt)) ltac:(apply Z_to_bv_eqm; rewrite ?Z.shiftl_mul_pow2 by lia; clear -NC0 NF; Z.div_mod_to_equations; lia).
  setreg 12 (Z_to_bv 64 (au + 0 * S)) ltac:(f_equal; clear; lia).
  eapply evtF_cut.
  { eapply (fill_loop_spec RNG' _ 0 ncnt _ au S ws); try reflexivity.
    - clear -NCP; lia.
    - rewrite LWS; clear; lia.
    - cbn [Z.to_nat fvals seq map rev]. rewrite app_nil_r. exact AR.
    - exact MI2.
    - clear -MU; lia.
    - clear -SZ; lia.
    - clear -NC1 MU MUX SP1 SP2 HC; lia.
    - clear -SP1 NF HC; lia.
    - clear -SP1 SP2 HC NF NEWB NC0; lia.
    - intros kk Hkk. assert (M4 : exists q, mfa = 4 * q) by (exists (mfa / 4); clear -MFAM; Z.div_mod_to_equations; lia). destruct M4 as [q Hq].
      with_box DISJ ltac:(destruct DX as [(LE & Enew & _ & _)|(LT & Enew & _ & _ & _ & GR1 & _)];
        [ eapply rng_sub'; [exact RFJ|]; clear -Hkk LE MFA NF NC0; lia
        | destruct (Z_lt_le_dec (4 * nf + 4 * kk + 3) mfa) as [LO4|HI4];
          [ eapply rng_sub'; [exact RFJ|]; clear -Hkk LO4 MFA NF NC0; lia
          | eapply rng_sub'; [exact GR1|]; clear -Hkk HI4 MFA NF NC0 NEWB Hq; lia ] ]). }
  cbv beta. intros ms' (a4y & a5y & m3 & -> & MU3 & WM3 & MI3 & AR3).
  replace (Z_to_bv 64 (au + 0 * S)) with (Z_to_bv 64 au : word) by (f_equal; clear; lia).
  eapply FIN; [exact MU3 | exact WM3 | exact MI3 | exact AR3].
Qed.

(* [comment removed for export] *)
Definition populate_ret (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c req lo : Z) (sj : list word) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  fp_le RNG RNG' /\
  exists mu' mfa' ncnt sj' (stm' : word),
     (* [comment removed for export] *)
     (   (au + req * S <= mu /\ mu' = mu)
      \/ ((mu < au + req * S /\ mu' + 64 <= UWIN) /\ mu' = mu + rup (au + req * S - mu) K_USER_MAP   (* [comment removed for export] *)
          /\ rw_cells asegs m' (RB + mu) [CB (Z.to_nat (mu' - mu)) (repeat (Z_to_bv 8 0) (Z.to_nat (mu' - mu)))]
          /\ fill_at m' (shad (RB + mu)) (shlen (mu' - mu)) 0xfa
          /\ rng RNG' (RB + mu) (mu' - mu) /\ rng RNG' (shad (RB + mu)) (shlen (mu' - mu)) /\ fp_bw RNG'))
  /\ mu <= mu' <= K_FREEARR_OFF /\ mu' mod K_USER_MAP = 0
  /\ ncnt = (mu' - au) / S /\ 0 <= ncnt
     (* [comment removed for export] *)
  /\ (   (4 * (nf + ncnt) <= mfa /\ mfa' = mfa)
      \/ (mfa < 4 * (nf + ncnt) /\ mfa' = rup (4 * (nf + ncnt)) K_FREEARR_MAP
          /\ fill_at m' (shad (FA + mfa)) (shlen (mfa' - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (mfa' - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (mfa' - mfa)) /\ fp_bw RNG'))
  /\ 4 * (nf + ncnt) <= mfa' <= K_FREEARR_MAX /\ mfa <= mfa' /\ mfa' mod K_FREEARR_MAP = 0
  /\ u32arr asegs m' (FA + 4 * nf) (fvals au S (Z.to_nat ncnt))
  /\ junk_at m' (FA + 4 * (nf + ncnt)) (mfa' - 4 * (nf + ncnt))
     (* [comment removed for export] *)
  /\ st2 = put_cls c (mkAClass mu' (au + ncnt * S) (nf + ncnt) mfa' (c_count r)) st
     (* [comment removed for export] *)
  /\ munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp);
            (RB + mu, RB + mu'); (shad (RB + mu), shad (RB + mu) + shlen (mu' - mu));
            (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
            (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
            (RI + 16, RI + 56); (RI + 68, RI + 69)]%Z m m'
  /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
     (* [comment removed for export] *)
  /\ rw_cells asegs m' (RI + 16)
       [C8 (Z_to_bv 64 (nf + ncnt)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 (au + ncnt * S)); C8 (Z_to_bv 64 0);
        C8 (Z_to_bv 64 mu'); C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m' (RI + 68) [C1 (Z_to_bv 8 0)]
  /\ u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ rw_cells asegs m' (al_t L + 2792) [C8 stm']
  /\ azero m' (shad (RB + mu')) (shlen (K_FREEARR_OFF - mu'))
  /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ m3_cells L m'.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma pop_map_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (rav sp gp tp t0 t1 t2 s0v s1v a6 a7 s2v s3v s4v s5v s6v s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rax a1x a2x a3x a4x a5x s6x : word)
    (F : bvmap 5 word) fc (m1 : amem) (L : alayout) (st : astate) (c req lo : Z) (sj : list word) (stm : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk asegs m1 lo (bv_unsigned sp + -64) -> ATOP <= lo -> lo <= bv_unsigned sp - POPULATE_STACK ->
  mem_inv asegs m1 -> tp = Z_to_bv 64 ATP ->
  rw_cells asegs m1 (bv_unsigned sp + -64) [C8 s6v; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  m3_cells L m1 ->
  rw_cells asegs m1 (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m1 (RI + 68) [C1 (Z_to_bv 8 0)] ->
  u64arr asegs m1 (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells asegs m1 (al_t L + 2792) [C8 stm] ->
  rw_cells asegs m1 (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  azero m1 (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m1 (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  (* [comment removed for export] *)
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0 <= req < 2^31 -> mu < au + req * S ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  rng RNG (FA + 4 * nf) (mfa - 4 * nf) ->
  AIMG_HI <= al_ctx L ->      (* [comment removed for export] *)
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      populate_ret L RNG sp st c req lo sj m1 st2 RNG' m' ->
      implS asegs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR rav sp gp tp t0' t1' t2' s0v s1v (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2v s3v s4v s5v s6v s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc rav) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG (fun ms' => implS asegs RNG (aembed ATOP (populate_free_array st c req k)) (epostF Q) ms')
    (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 RI) (Z_to_bv 64 (al_t L + 2768)) (Z_to_bv 64 AINSTANCE)
             a1x a2x a3x a4x a5x a6 a7
             (Z_to_bv 64 RB) (Z_to_bv 64 (au + req * S)) (Z_to_bv 64 mu) (Z_to_bv 64 S) s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x42480) fc None m1 (seg_rom asegs)).
Proof.
  intros until fj. cbv zeta.
  intros ST CEIL LO MI TP FR MC REG EXH STATS LSJ STM FJ AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM REQ LT
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFJ CXI TIC KONT. band_lin.   (* [comment removed for export] *)
  pose proof T0 as TB. unfold sclr, KLS in TB.   (* [comment removed for export] *)
  box TCX. box SCX. box TSP.
  pose proof MC as MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE).
  unfold AIMG_HI, AINSTANCE, ATP88, ATSD, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  pose proof (size_of_class_pos c ltac:(unfold K_NUM_CLASSES; exact HC)) as [SZ SZ32].
  set (S := size_of_class c) in *.
  set (mu := c_mapped_user (get_cls st c)) in *. set (au := c_allocated_user (get_cls st c)) in *.
  set (nf := c_num_freed (get_cls st c)) in *. set (mfa := c_mapped_free_array (get_cls st c)) in *.
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (RBE : aregion L c = al_space_beg L + c * 4294967296) by (unfold aregion, K_REGION; change (2^32) with 4294967296; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  rewrite RIE in REG, EXH, RRI |- *. rewrite RBE in AZU |- *. rewrite FAE in FJ, AZF, RFJ.
  set (total := au + req * S) in *.
  assert (TOT : mu < total < 2^48) by (subst total; clear -LT MU MUX REQ SZ; nia).
  pose proof (rup18_facts (total - mu) ltac:(clear -TOT; lia)) as (RU1 & RU2 & RU3).
  set (ums := rup (total - mu) 262144) in *.
  pose proof (munch_refl [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp)]%Z m1) as MUN.
  pose proof (wmono_refl asegs m1) as WM.
  (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ ?P _ =>
  assert (JOIN : forall a1z : word,
    evtF asegs RNG P
      (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 (al_space_beg L + 137438953472 + c * 128))
               (Z_to_bv 64 (al_t L + 2768)) (Z_to_bv 64 872344) a1z a2x a3x a4x a5x a6 a7
               (Z_to_bv 64 (al_space_beg L + c * 4294967296)) (Z_to_bv 64 total) (Z_to_bv 64 mu) (Z_to_bv 64 S) s6x s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x42484) fc None m1 (seg_rom asegs)))
  end.
  2:{ step. if_cases KZ; zify_cond KZ.                        (* [comment removed for export] *)
      - step. step. if_lit.                                   (* [comment removed for export] *)
        step. step.                                           (* [comment removed for export] *)
        rewrite ?unsigned_lit in KZ by (clear -MU MUX; lia). rewrite <- KZ. apply JOIN.
      - apply JOIN. }
  intros a1z.
  zstep. zstep. zstep. zstep. zstep.                           (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  zstep.                                                       (* [comment removed for export] *)
  setreg 19 (Z_to_bv 64 ums)
    ltac:(f_equal; rewrite zb_lxor_ones by (clear -MU MUX; lia);
          pose proof (Z.mod_pos_bound (total + (18446744073709551615 - mu)) 18446744073709551616 ltac:(clear; lia)) as B;
          rewrite land_align2p18 by exact B; subst ums; unfold rup; clear -TOT MU B; Z.div_mod_to_equations; lia).
  step. zstep. zstep. zstep. zstep.                            (* [comment removed for export] *)
  step. if_cases KX; zify_cond KX.                             (* [comment removed for export] *)
  { (* [comment removed for export] *)
    apply evtF_done. rewrite populate_unfold. cbv zeta. unfold K_FREEARR_OFF, K_USER_MAP. fold S mu au. fold total. fold ums.
    replace (total <=? mu) with false by (symmetry; apply Z.leb_gt; clear -TOT; lia).
    replace (3758096384 <? mu + ums) with true by (symmetry; apply Z.ltb_lt; rewrite ?unsigned_lit in KX by (clear -MU MUX RU1 TOT; lia); clear -KX MU RU1 TOT; lia).
    cbv beta iota. rewrite aembed_aundef_. apply implF_ret_unr. }
  assert (KX' : mu + ums <= 3758096384) by (rewrite ?unsigned_lit in KX by (clear -MU MUX RU1 TOT; lia); clear -KX MU RU1 TOT; lia). clear KX.
  lstep.                                                       (* [comment removed for export] *)
  zstep.                                                       (* [comment removed for export] *)
  setreg 20 (Z_to_bv 64 (al_space_beg L + c * 4294967296 + mu)) ltac:(f_equal; clear; lia).
  step. if_lit.                                                (* [comment removed for export] *)
  step. zstep. step. step. step.                               (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  (* [comment removed for export] *)
  apply evtF_done. rewrite populate_unfold. cbv zeta. unfold K_FREEARR_OFF, K_USER_MAP. fold S mu au. fold total. fold ums.
  replace (total <=? mu) with false by (symmetry; apply Z.leb_gt; clear -TOT; lia).
  replace (3758096384 <? mu + ums) with false by (symmetry; apply Z.ltb_ge; exact KX').
  cbv beta iota.
  (* [comment removed for export] *)
  destruct (UWIN <? mu + ums + 64) eqn:KW; [rewrite aembed_aundef_; apply implF_ret_unr|]. apply Z.ltb_ge in KW.
  unfold ev. rewrite aembed_vis. cbn [aev_tree]. unfold PROT_RW, F_FIXED.
  unfold region_beg, K_REGION. change (2^32) with 4294967296. rewrite SBE.
  set (BEG := al_space_beg L + c * 4294967296 + mu) in *.
  assert (BEGF : BEG mod 4096 = 0 /\ 0x10007fff8000 <= BEG /\ BEG + ums <= al_space_beg L + c * 4294967296 + 3758096384 /\ ums mod 4096 = 0 /\ 0 < ums /\ BEG mod 8 = 0).
  { subst BEG. clear -SP1 SP3 HC MU MUM KX' RU1 RU2 TOT. Z.div_mod_to_equations. lia. }
  destruct BEGF as (BG1 & BG2 & BG3 & BG4 & BG5 & BG8).
  name_sp sp (-64).
  eapply rmap_spec with (addr := BEG) (size := ums) (lo := lo).
  all: try lazymatch goal with
       | |- stk _ _ _ _ => rewrite Hsp; eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => rewrite Hsp; clear -LO; lia
       | |- mem_inv _ _ => assumption
       | |- rmap_cells _ => exact RC
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => rewrite Hsp; solve_rng
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => reflexivity
       | |- _ mod 4096 = 0 => assumption
       | |- 0 < _ => exact BG5
       end.
  all: try (unfold AIMG_HI; clear -BG1 BG2 BG3 BG4 BG5 SP2 CEIL LO HC; rewrite ?unsigned_lit by lia; lia).
  { (* [comment removed for export] *)
    intros a RNG' ms' NE P1 P2. unfold fixed_answer_ok, is_err, TWO64.
    replace (2 ^ 64 - 4096 <? a) with false by (symmetry; apply Z.ltb_ge; clear -P2 BG5; atop_facts; lia).
    replace (a =? BEG) with false by (symmetry; apply Z.eqb_neq; exact NE). cbn [negb orb]. rewrite aembed_aundef_. apply implF_ret_unr. }
  (* [comment removed for export] *)
  intros RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' RP.
  destruct RP as (FPLE & _ & MU2 & WM2 & MI2 & ST2 & ZNEW & GR1 & GR2 & BW1 & RC2). unname_sp.
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RCTX.
  apply (rng_fp_le _ _ _ _ FPLE) in RT. apply (rng_fp_le _ _ _ _ FPLE) in RRI. apply (rng_fp_le _ _ _ _ FPLE) in RFJ.
  assert (SHB : 0x2008fff7000 <= shad BEG /\ shad BEG + shlen ums <= 0x10007fff8000 /\ 0 < shlen ums
                /\ shad BEG + shlen ums = shad (BEG + ums) /\ shad (BEG + ums) + shlen (3758096384 - (mu + ums)) <= 0x10007fff8000
                /\ shad BEG + shlen (3758096384 - mu) <= 0x10007fff8000).
  { rewrite !shad_div, !shlen_div. unfold ASHOFF. subst BEG. clear -BG1 BG2 BG3 BG4 BG5 SP1 SP2 HC MU KX'. Z.div_mod_to_equations. lia. }
  destruct SHB as (SHB1 & SHB2 & SHB3 & SHB4 & SHB5 & SHB6).
  (* [comment removed for export] *)
  xport FR MU2 WM2 ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC; lia).
  xport REG MU2 WM2 ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC; lia).
  xport EXH MU2 WM2 ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC; lia).
  xport STATS MU2 WM2 ltac:(rewrite LSJ; ub TSP; clear -SPR CEIL LO BG2 BG3 SP2 HC T0 T1 MU Y TIC TB; subst BEG; lia).
  xport STM MU2 WM2 ltac:(ub TSP; clear -SPR CEIL LO BG2 BG3 SP2 HC T0 T1 MU Y TIC TB; subst BEG; lia).
  xport FJ MU2 WM2 ltac:(clear -SPR CEIL LO BG2 BG3 SP2 HC MFA NF; subst BEG; lia).
  assert (AZU2 : azero m2 (shad BEG) (shlen (3758096384 - mu))).
  { eapply azero_frame; [exact AZU | exact MU2 | exact WM2 |]. intros _; cbn [disjoint_from].
    clear -SPR CEIL LO SHB6 BG2. lia. }
  assert (AZF2 : azero m2 (shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)) (shlen (536870912 - mfa))).
  { eapply azero_frame; [exact AZF | exact MU2 | exact WM2 |]. intros _; cbn [disjoint_from].
    rewrite !shad_div, !shlen_div in *. unfold ASHOFF in *. clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MFA NF. subst BEG. Z.div_mod_to_equations. lia. }
  clear ST MI.
  (* [comment removed for export] *)
  assert (MUW : munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp); (BEG, BEG + ums); (shad BEG, shad BEG + shlen ums);
                       (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
                       (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56)]%Z m1 m2).
  { eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  clear MU2 MUN.
  assert (WOK : Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv))
                [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp); (BEG, BEG + ums); (shad BEG, shad BEG + shlen ums);
                 (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
                 (al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56)]%Z).
  { ub SCX. ub TCX. unfold AIMG_HI, AIMG_LO.
    do 6 (apply Forall_cons; [cbn [fst snd]; clear -SPR CEIL LO CX0 CX1 T0 T1 TIC SP1 SP2 HC MU BG2 BG3 SHB1 SHB2 SHB3 Y Y0 CXI TB; with_band CX0 ltac:(lia) |]). apply Forall_nil. }   (* [comment removed for export] *)
  assert (MC2 : m3_cells L m2) by (eapply m3_cells_frame; [exact MC | exact MUW | exact WM2 | exact WOK]).
  clear TI TK T88 TSD CT ISB IREL ISE IPRE PC RC.
  pose proof MC2 as MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE). unfold ATP88, ATSD in T88, TSD.
  (* [comment removed for export] *)
  unfold fixed_answer_ok, is_err, TWO64. rewrite Z.eqb_refl.
  replace (2 ^ 64 - 4096 <? BEG) with false by (symmetry; apply Z.ltb_ge; clear -BG3 BG5 SP2 HC; lia). cbn [negb orb].
  replace (ret_pc (Z_to_bv 64 271616)) with (Z_to_bv 64 271616 : word) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  iprefix.
  step. if_cases K1; zify_cond K1. { exfalso. clear -K1 BG2 BG3 SP2 HC. rewrite ?unsigned_lit in K1 by lia. lia. }   (* [comment removed for export] *)
  step. step. if_cases K2; zify_cond K2. { exfalso. clear -K2. lia. }                                                 (* [comment removed for export] *)
  step. step. step.                                            (* [comment removed for export] *)
  pose proof (azero_cb m2 _ _ (shlen ums) AZU2 ltac:(rewrite !shlen_div; clear -MU KX' RU1 TOT; Z.div_mod_to_equations; lia)) as SHCB.
  step. with_band CX0 ltac:(with_band T0 ltac:(call_sp (poison_shadow_spec RNG' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BEG ums 250 lo))).   (* [comment removed for export] *)
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- poison_cells _ => exact PC
       | |- @eq word _ _ => reflexivity
       | |- rw_cells _ _ (shad _) _ => exact SHCB
       | |- rng _ (shad _) _ => exact GR2
       | |- rng _ _ _ => solve_rng
       end.
  all: try (atop_facts; clear -BG1 BG2 BG3 BG4 BG5 BG8 SP2 CEIL LO HC; rewrite ?shlen_div; first [lia | Z.div_mod_to_equations; lia]).
  all: try (unfold ablk; right; unfold K_SPACE_SIZE in *; clear -BG2 BG3 SP1 SP2 SP3 HC; lia).   (* [comment removed for export] *)
  all: match goal with |- evtF _ _ _ _ => idtac | |- ?G => idtac "REM-POISON" G end.
  (* [comment removed for export] *)
  step. with_band T0 ltac:(call_sp (thread_stats_spec RNG' (al_ctx L) (al_t L) lo)).   (* [comment removed for export] *)
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => eassumption
       | |- mem_inv _ _ => assumption
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- rw_cells _ _ _ _ => assumption
       | |- rng _ _ _ => solve_rng
       end.
  all: try (unfold AIMG_HI; clear -CEIL LO CX0 CX1 T0 T1 CXI TIC TB; lia).
  aload STATS 9 (al_t L + 2800 + 72). aload STATS 10 (al_t L + 2800 + 80).
  zstep. zstep.                                                (* [comment removed for export] *)
  (* [comment removed for export] *)
  snapshot [(al_t L + 2800, al_t L + 3168)]%Z MUs WMs.
  box CT. box REG. box ZNEW. box POST. box FR. box EXH. box STM. box FJ.
  astore STATS 9. astore STATS 10.
  carry CT MUs WMs ltac:(ub TCX; clear -CX0 CX1 T0 T1 Y TIC CXI TB; lia).
  carry REG MUs WMs ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 Y TIC TB; lia).
  carry ZNEW MUs WMs ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 MU BG2 BG3 BG5 Y TIC TB; subst BEG; lia).
  carry POST MUs WMs ltac:(clear -SHB1 SHB2 SHB3 T0 T1 TIC TB; with_band T0 lia).   (* [comment removed for export] *)
  carry FR MUs WMs ltac:(clear -SPR CEIL LO T0 T1 TIC TB; lia).
  carry EXH MUs WMs ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 Y TIC TB; lia).
  carry STM MUs WMs ltac:(clear; lia).
  carry FJ MUs WMs ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 MFA NF Y TIC TB; lia).
  clear MUs WMs.
  step. zstep.                                                 (* [comment removed for export] *)
  setreg 9 (Z_to_bv 64 (al_t L + 2792)) ltac:(f_equal; clear; lia).
  assert (AMO : amo_aligned AD (Z_to_bv 64 (al_t L + 2792)) = true) by (apply amo_alignedD_intro; [clear -T0 T1 TIC TB; lia| clear -TAL; Z.div_mod_to_equations; lia]).
  snapshot [(al_t L + 2792, al_t L + 2800)]%Z MUa WMa.
  box CT. box REG. box ZNEW. box POST. box FR. box EXH. box FJ. box STATS.
  amo_stepA AMO.                                               (* [comment removed for export] *)
  carry CT MUa WMa ltac:(ub TCX; clear -CX0 CX1 T0 T1 Y TIC CXI TB; lia).
  carry REG MUa WMa ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 Y TIC TB; lia).
  carry ZNEW MUa WMa ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 MU BG2 BG3 BG5 Y TIC TB; subst BEG; lia).
  carry POST MUa WMa ltac:(clear -SHB1 SHB2 SHB3 T0 T1 TIC TB; with_band T0 lia).   (* [comment removed for export] *)
  carry FR MUa WMa ltac:(clear -SPR CEIL LO T0 T1 TIC TB; lia).
  carry EXH MUa WMa ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 Y TIC TB; lia).
  carry FJ MUa WMa ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 MFA NF Y TIC TB; lia).
  carry STATS MUa WMa ltac:(rewrite ?upd_length, LSJ; clear; lia).
  clear MUa WMa.
  step. step. zstep.                                           (* [comment removed for export] *)
  snapshot [(al_space_beg L + 137438953472 + c * 128 + 16, al_space_beg L + 137438953472 + c * 128 + 56)]%Z MUr WMr.
  box CT. box ZNEW. box POST. box FR. box STM. box FJ. box STATS.
  step.                                                        (* [comment removed for export] *)
  carry CT MUr WMr ltac:(ub SCX; clear -HC CX0 CX1 SP1 SP2 Y CXI; lia).
  carry ZNEW MUr WMr ltac:(clear -HC SP1 SP2 MU BG2 BG3 BG5; subst BEG; lia).
  carry POST MUr WMr ltac:(clear -SHB1 SHB2 SHB3 SP1 SP2 HC; lia).
  carry FR MUr WMr ltac:(clear -SPR CEIL LO SP1 SP2 HC; lia).
  carry STM MUr WMr ltac:(ub TSP; clear -HC T0 T1 SP1 SP2 Y TIC TB; lia).
  carry FJ MUr WMr ltac:(clear -HC SP1 SP2 MFA NF; lia).
  carry STATS MUr WMr ltac:(rewrite ?upd_length, LSJ; ub TSP; clear -HC T0 T1 SP1 SP2 Y TIC TB; lia).
  clear MUr WMr.
  (* [comment removed for export] *)
  set (st1 := put_cls c (cls_set_mapped_user (mu + ums) (get_cls st c)) st) in *.
  assert (GC : get_cls st1 c = cls_set_mapped_user (mu + ums) (get_cls st c)) by (apply get_cls_put_cls_eq).
  replace (Z_to_bv 64 (mu + ums)) with (Z_to_bv 64 (c_mapped_user (get_cls st1 c)) : word) by (rewrite GC; reflexivity).
  replace (Z_to_bv 64 au) with (Z_to_bv 64 (c_allocated_user (get_cls st1 c)) : word) by (rewrite GC; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (m3_cells_frame L m1 mm _ MC MUW WM2 WOK) as MC3 end.
  eapply pop_tail_spec with (lo := lo).
  all: try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => clear -LO; lia
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => exact MC3
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => rewrite RIE; by_GC GC; exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => rewrite RIE; exact EXH
       | |- rw_cells _ _ (afreearr _ _ + _) _ => rewrite FAE; by_GC GC; exact FJ
       | |- u64arr _ _ _ _ => exact STATS
       | |- length _ = _ => rewrite ?upd_length; exact LSJ
       | |- azero _ _ _ => rewrite FAE; by_GC GC; unfold K_FREEARR_MAX; eapply azero_frame; [exact AZF | exact MUW | exact WM2 |];
                            intros _; cbn [disjoint_from]; rewrite !shad_div, !shlen_div in *; unfold ASHOFF in *;
                            clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MFA NF T0 TB MU TIC; subst BEG; Z.div_mod_to_equations; lia
       | |- (forall r', put_cls _ r' _ = put_cls _ r' _) => intros r'; apply put_cls_put_cls
       | |- a_space_beg _ = _ => exact SBE
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => rewrite RIE; exact RRI
       | |- rng _ (afreearr _ _ + _) _ => rewrite FAE; by_GC GC; exact RFJ
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       end.
  all: try (by_GC GC; unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
            clear KONT; fold S mu au nf mfa; first [assumption | clear -MU MUX KX' RU1 TOT AUM NF NFA MFA MFAM HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC CXI TB; lia]).
  (* [comment removed for export] *)
  intros st2 RNG'' m'' t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' TR.
  eapply KONT.
  unfold tail_ret in TR. rewrite GC in TR. cbn [c_mapped_user c_allocated_user c_num_freed c_mapped_free_array c_count cls_set_mapped_user] in TR.
  fold mu au nf mfa in TR. fold S in TR. rewrite FAE, RIE in TR. unfold K_FREEARR_MAX, K_FREEARR_MAP in TR.
  destruct TR as (FPLE2 & mfa' & sj'' & FDISJ & NEWB & NEWM & NEWMOD & AR & JR & ST2EQ & MUT & WMT & MIT & STT & REGT & EXHT & STATST & LSJT & AZT & MCT).
  box FDISJ.
  unfold populate_ret, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP. cbv zeta. fold S mu au nf mfa. rewrite FAE, RIE, RBE. fold total. fold ums. fold BEG.
  split; [eapply fp_le_trans; [exact FPLE | exact FPLE2]|].
  lazymatch type of STM with rw_cells _ _ _ [C8 ?w] => exists (mu + ums), mfa', ((mu + ums - au) / S), sj'', w end.
  replace (mu + ums - mu) with ums by (clear; lia).
  replace (al_space_beg L + c * 4294967296 + (mu + ums)) with (BEG + ums) by (subst BEG; clear; lia).
  (* [comment removed for export] *)
  assert (DJU : forall lo' hi', (hi' <= BEG \/ BEG + ums <= lo') -> (hi' <= shad BEG \/ shad BEG + shlen ums <= lo') ->
                 (hi' <= al_t L + 2792 \/ al_t L + 2800 <= lo') -> True) by (intros; exact I).
  assert (BW2 : fp_bw RNG'').
  { with_box FDISJ ltac:(destruct DX as [(_ & _ & Erng)|(_ & _ & _ & _ & _ & BWx)]; [rewrite Erng; exact BW1| exact BWx]). }
  split. { right. split; [split; [exact LT| exact KW]|]. split; [reflexivity|].
           split; [| split; [| split; [eapply rng_fp_le; [exact FPLE2| exact GR1] | split; [eapply rng_fp_le; [exact FPLE2| exact GR2]| exact BW2]]]].
           - eapply cells_frame; [exact ZNEW | exact MUT | exact WMT |].
             cbn [disjoint_from cells_size csize Nat.add]. rewrite ?Z2Nat.id by (clear -BG5; lia).
             ub TSP. clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MU MFA NF NEWB NEWM T0 T1 SHB1 SHB2 Y TIC TB. rewrite !shad_div, !shlen_div in *. unfold ASHOFF in *. subst BEG.
             Z.div_mod_to_equations. lia.
           - eapply fill_frame; [exact POST | exact MUT | exact WMT |]. intros _. cbn [disjoint_from].
             ub TSP. clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MU MFA NF NEWB NEWM T0 T1 SHB1 SHB2 SHB3 Y TIC TB. rewrite !shad_div, !shlen_div in *. unfold ASHOFF in *. subst BEG.
             Z.div_mod_to_equations. lia. }
  split; [clear -KX' BG5; lia|]. split; [clear -MUM RU2; Z.div_mod_to_equations; lia|].
  split; [reflexivity|]. split; [apply Z.div_pos; clear -MU BG5 SZ; lia|].
  split; [with_box FDISJ ltac:(destruct DX as [(LE & Emfa & _)|RR]; [left; split; [exact LE| exact Emfa] | right; exact RR])|]. split; [exact NEWB|]. split; [exact NEWM|]. split; [exact NEWMOD|].
  split; [exact AR|]. split; [exact JR|]. split; [exact ST2EQ|].
  split. { eapply munch_trans; [eapply munch_weaken; [| exact MUW] | eapply munch_weaken; [| exact MUT]]; unfold sub_fp; cbn [outside]; subst BEG;
           clear -NEWB NEWM MFA NF BG5; intros x Hx; lia. }
  split; [eapply wmono_trans; [exact WM2 | exact WMT]|]. split; [exact MIT|]. split; [exact STT|].
  split; [exact REGT|]. split; [exact EXHT|]. split; [exact STATST|]. split; [exact LSJT|].
  split. { eapply cells_frame; [exact STM | exact MUT | exact WMT |]. cbn [disjoint_from cells_size csize Nat.add].
           ub TSP. clear -SPR CEIL LO SP1 SP2 HC MFA NF NEWB NEWM T0 T1 Y TIC TB. rewrite !shad_div, !shlen_div in *. unfold ASHOFF in *. Z.div_mod_to_equations. lia. }
  split. { (* [comment removed for export] *)
           pose proof (azero_split m1 _ _ (shlen ums) AZU ltac:(rewrite !shlen_div; clear -KX' BG5 MU; Z.div_mod_to_equations; lia)) as AZT'.
           rewrite SHB4 in AZT'.
           replace (shlen (3758096384 - mu) - shlen ums) with (shlen (3758096384 - (mu + ums))) in AZT'
             by (rewrite !shlen_div; clear -MUM RU2 BG4; Z.div_mod_to_equations; lia).
           eapply azero_frame; [eapply azero_frame; [exact AZT' | exact MUW | exact WM2 |] | exact MUT | exact WMT |];
             intros _; cbn [disjoint_from]; ub TSP; clear -SPR CEIL LO BG2 BG3 BG5 SP1 SP2 HC MU MFA NF NEWB NEWM T0 T1 SHB1 SHB2 SHB3 SHB4 SHB5 KX' Y TIC TB;
             rewrite !shad_div, !shlen_div in *; unfold ASHOFF in *; subst BEG; Z.div_mod_to_equations; lia. }
  split; [exact AZT | exact MCT].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma populate_ret_pre : forall L RNG sp st c req lo sj m m1 st2 RNG' m',
  munch [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp)]%Z m m1 -> wmono asegs m m1 ->
  populate_ret L RNG sp st c req lo sj m1 st2 RNG' m' -> populate_ret L RNG sp st c req lo sj m st2 RNG' m'.
Proof.
  intros until m'. intros MU0 WM0 PR. unfold populate_ret in *. cbv zeta in PR. cbv zeta.
  destruct PR as (FP & mu' & mfa' & ncnt & sj' & stm' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & MU & WM & REST).
  split; [exact FP|]. exists mu', mfa', ncnt, sj', stm'.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|].
  split; [exact H7|]. split; [exact H8|]. split; [exact H9|]. split; [exact H10|]. split; [exact H11|]. split; [exact H12|].
  split. { eapply munch_trans; [eapply munch_weaken; [| exact MU0] | exact MU]. unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  split; [eapply wmono_trans; [exact WM0 | exact WM]|]. exact REST.
Qed.

Lemma tail_to_populate : forall L RNG (sp : word) st c req lo sj m1 (stm : word) st2 RNG' m',
  let r := get_cls st c in let S := size_of_class c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  au + req * S <= mu -> 0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> 0 < S ->
  0 <= nf -> 4 * nf <= mfa -> 1 <= c < K_NUM_CLASSES ->
  ATOP <= lo -> lo <= bv_unsigned sp - POPULATE_STACK ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rw_cells asegs m1 (al_t L + 2792) [C8 stm] ->
  azero m1 (shad (aregion L c + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  tail_ret L RNG sp st st c lo m1 st2 RNG' m' -> populate_ret L RNG sp st c req lo sj m1 st2 RNG' m'.
Proof.
  intros until m'. cbv zeta. intros LE MU MUX MUM SZ NF MFA HC CEIL LO SP1 SP2 SP3 T0 T1 TSP STM AZU TIC TR. band_lin.   (* [comment removed for export] *)
  pose proof T0 as TB. unfold sclr, KLS in TB.   (* [comment removed for export] *)
  unfold K_NUM_CLASSES, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *. change (2^37) with 137438953472 in *.
  assert (RBE : aregion L c = al_space_beg L + c * 4294967296) by (unfold aregion, K_REGION; change (2^32) with 4294967296; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  unfold tail_ret, K_FREEARR_MAX, K_FREEARR_MAP in TR. cbv zeta in TR. rewrite FAE, RIE in TR.
  destruct TR as (FP & mfa' & sj' & FDISJ & NEWB & NEWM & NEWMOD & AR & JR & ST2EQ & MUT & WMT & MIT & STT & REGT & EXHT & STATST & LSJT & AZT & MCT).
  unfold populate_ret, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP. cbv zeta. rewrite FAE, RBE, RIE. rewrite RBE in AZU.
  set (mu := c_mapped_user (get_cls st c)) in *. set (au := c_allocated_user (get_cls st c)) in *.
  set (nf := c_num_freed (get_cls st c)) in *. set (mfa := c_mapped_free_array (get_cls st c)) in *. set (S := size_of_class c) in *.
  assert (SHF : shad (al_space_beg L + c * 4294967296 + mu) + shlen (3758096384 - mu) <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)
                /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) + shlen (mfa' - mfa) <= 0x10007fff8000
                /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa) <= 0x10007fff8000
                /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)).   (* [comment removed for export] *)
  { rewrite !shad_div, !shlen_div. unfold ASHOFF. clear -MU MUX MUM NF MFA NEWB NEWM HC SP1 SP2 SP3. Z.div_mod_to_equations. lia. }
  destruct SHF as (SHF1 & SHF2 & SHF3 & SHF4).
  split; [exact FP|]. exists mu, mfa', ((mu - au) / S), sj', stm.
  split; [left; split; [exact LE| reflexivity]|].
  split; [clear -MU MUX; lia|]. split; [exact MUM|]. split; [reflexivity|]. split; [apply Z.div_pos; clear -MU SZ; lia|].
  split; [destruct FDISJ as [(LE2 & Emfa & _)|RR]; [left; split; [exact LE2| exact Emfa] | right; exact RR]|].
  split; [exact NEWB|]. split; [exact NEWM|]. split; [exact NEWMOD|].
  split; [exact AR|]. split; [exact JR|]. split; [exact ST2EQ|].
  split. { eapply munch_weaken; [| exact MUT]. unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  split; [exact WMT|]. split; [exact MIT|]. split; [exact STT|]. split; [exact REGT|]. split; [exact EXHT|]. split; [exact STATST|]. split; [exact LSJT|].
  split. { eapply cells_frame; [exact STM | exact MUT | exact WMT |]. cbn [disjoint_from cells_size csize Nat.add].
           clear -CEIL LO SP1 SP2 HC NF MFA NEWB NEWM T0 T1 TSP SHF2 SHF4 TIC TB. pose proof (bv_unsigned_in_range 64 sp). lia. }
  split. { eapply azero_frame; [exact AZU | exact MUT | exact WMT |]. intros _. cbn [disjoint_from].
           assert (SLO : 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + mu)) by (rewrite shad_div; unfold ASHOFF; clear -SP1 HC MU; Z.div_mod_to_equations; lia).
           clear -CEIL LO SP1 SP2 HC NF MFA NEWB NEWM T0 T1 TSP SHF1 SHF2 SHF3 SLO MU TIC TB. pose proof (bv_unsigned_in_range 64 sp). lia. }
  split; [exact AZT | exact MCT].
Qed.

Lemma populate_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c req lo : Z) (sj : list word) (stm : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - POPULATE_STACK ->
  mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 (al_t L + 2768) -> a2 = Z_to_bv 64 c -> a3 = Z_to_bv 64 RI -> a4 = Z_to_bv 64 req ->
  m3_cells L m ->
  rw_cells asegs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells asegs m (al_t L + 2792) [C8 stm] ->
  rw_cells asegs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  (* [comment removed for export] *)
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0 <= req < 2^31 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  rng RNG (FA + 4 * nf) (mfa - 4 * nf) ->
  AIMG_HI <= al_ctx L ->      (* [comment removed for export] *)
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      populate_ret L RNG sp st c req lo sj m st2 RNG' m' ->
      implS asegs RNG' (aembed ATOP (k st2 true)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (aembed ATOP (populate_free_array st c req k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 populate_entry) fc None m (seg_rom asegs)).
Proof.
  intros until fj. cbv zeta.
  intros ST CEIL LO MI TP -> -> -> -> -> MC REG EXH STATS LSJ STM FJ AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM REQ
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFJ CXI TIC KONT. band_lin.   (* [comment removed for export] *)
  pose proof T0 as TB. unfold sclr, KLS in TB.   (* [comment removed for export] *)
  box TCX. box SCX. box TSP.
  pose proof MC as MC0. destruct MC0 as (PC & RC & TI & TK & T88 & TSD & CT & ISB & IREL & ISE & IPRE).
  unfold AIMG_HI, AINSTANCE, ATP88, ATSD, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, populate_entry in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  pose proof (size_of_class_pos c ltac:(unfold K_NUM_CLASSES; exact HC)) as [SZ SZ32].
  set (S := size_of_class c) in *.
  set (mu := c_mapped_user (get_cls st c)) in *. set (au := c_allocated_user (get_cls st c)) in *.
  set (nf := c_num_freed (get_cls st c)) in *. set (mfa := c_mapped_free_array (get_cls st c)) in *.
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128) by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (RBE : aregion L c = al_space_beg L + c * 4294967296) by (unfold aregion, K_REGION; change (2^32) with 4294967296; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384) by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; change (2^32) with 4294967296; reflexivity).
  pose proof (munch_refl [(bv_unsigned sp - POPULATE_STACK, bv_unsigned sp)]%Z m) as MUN.
  pose proof (wmono_refl asegs m) as WM.
  set (total := au + req * S).
  assert (TOTB : 0 <= total < 2^48) by (subst total; clear -MU MUX REQ SZ; nia).
  iprefix.
  carve_frame 64%nat ST.
  do 9 step.                                                   (* [comment removed for export] *)
  step. step.                                                  (* [comment removed for export] *)
  rewrite RIE in REG, EXH, RRI |- *. rewrite RBE in AZU. rewrite FAE in FJ, AZF, RFJ.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
    assert (AZU1 : azero m1 (shad (al_space_beg L + c * 4294967296 + mu)) (shlen (3758096384 - mu)));
    [ eapply azero_frame; [exact AZU | exact MUN | exact WM |]; intros _; cbn [disjoint_from];
      rewrite shad_div, shlen_div; unfold ASHOFF; clear -SPR CEIL LO SP1 SP2 HC MU MUX; Z.div_mod_to_equations; lia |];
    assert (AZF1 : azero m1 (shad (al_space_beg L + c * 4294967296 + 3758096384 + mfa)) (shlen (536870912 - mfa)));
    [ eapply azero_frame; [exact AZF | exact MUN | exact WM |]; intros _; cbn [disjoint_from];
      rewrite shad_div, shlen_div; unfold ASHOFF; clear -SPR CEIL LO SP1 SP2 HC MFA NF; Z.div_mod_to_equations; lia |]
  end.
  clear AZU AZF.
  (* [comment removed for export] *)
  lazymatch goal with |- evtF _ _ ?P (MS _ _ _ _ _ ?m1 _) =>
  assert (MAPK : forall a1x a2x a3x a4x a5x a6x : word, mu < total ->
    evtF asegs RNG P
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 (al_space_beg L + 137438953472 + c * 128))
               (Z_to_bv 64 (al_t L + 2768)) (Z_to_bv 64 872344) a1x a2x a3x a4x a5x a6x a7
               (Z_to_bv 64 (al_space_beg L + c * 4294967296)) (Z_to_bv 64 total) (Z_to_bv 64 mu) (Z_to_bv 64 S) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x42480) fc None m1 (seg_rom asegs)));
  [ intros a1x a2x a3x a4x a5x a6x KM;
    eapply pop_map_spec with (lo := lo) (L := L) (st := st);
    try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => eapply m3_cells_frame; [exact MC | exact MUN | exact WM | apply Forall_cons; [cbn [fst snd]; clear -CEIL LO CX1 CXI; unfold AIMG_HI; lia | apply Forall_nil]]
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => rewrite RIE; exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => rewrite RIE; exact EXH
       | |- rw_cells _ _ (afreearr _ _ + _) _ => rewrite FAE; exact FJ
       | |- rw_cells _ _ (al_t _ + 2792) _ => exact STM
       | |- u64arr _ _ _ _ => exact STATS
       | |- length _ = _ => exact LSJ
       | |- azero _ (shad (aregion _ _ + _)) _ => rewrite RBE; exact AZU1
       | |- azero _ (shad (afreearr _ _ + _)) _ => rewrite FAE; exact AZF1
       | |- a_space_beg _ = _ => exact SBE
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => rewrite RIE; exact RRI
       | |- rng _ (afreearr _ _ + _) _ => rewrite FAE; exact RFJ
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       | |- forall st2, _ => intros * PR; eapply KONT; eapply populate_ret_pre; [exact MUN | exact WM | exact PR]
       end;
    unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
    clear KONT; first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM REQ KM LO HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC CXI TB; lia]
  | ]
  end.
  lazymatch goal with |- evtF _ _ ?P (MS _ _ _ _ _ ?m1 _) =>
  assert (TAILK : forall s1x s3x a1x a2x a4x a5x a6x : word, total <= mu ->
    evtF asegs RNG P
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 (al_space_beg L + 137438953472 + c * 128))
               s1x (Z_to_bv 64 872344) a1x a2x (Z_to_bv 64 au) a4x a5x a6x a7
               (Z_to_bv 64 (al_space_beg L + c * 4294967296)) s3x (Z_to_bv 64 mu) (Z_to_bv 64 S) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x42554) fc None m1 (seg_rom asegs)));
  [ intros s1x s3x a1x a2x a4x a5x a6x KM;
    eapply evtF_mono;
    [ eapply pop_tail_spec with (lo := lo) (L := L) (st := st) (st1 := st);
      try lazymatch goal with
       | |- evtF _ _ _ _ => idtac
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => eassumption
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => eapply m3_cells_frame; [exact MC | exact MUN | exact WM | apply Forall_cons; [cbn [fst snd]; clear -CEIL LO CX1 CXI; unfold AIMG_HI; lia | apply Forall_nil]]
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => rewrite RIE; exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => rewrite RIE; exact EXH
       | |- rw_cells _ _ (afreearr _ _ + _) _ => rewrite FAE; exact FJ
       | |- u64arr _ _ _ _ => exact STATS
       | |- length _ = _ => exact LSJ
       | |- azero _ (shad (afreearr _ _ + _)) _ => rewrite FAE; exact AZF1
       | |- (forall r', put_cls _ r' _ = put_cls _ r' _) => intros r'; reflexivity
       | |- a_space_beg _ = _ => exact SBE
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => rewrite RIE; exact RRI
       | |- rng _ (afreearr _ _ + _) _ => rewrite FAE; exact RFJ
       | |- rng _ _ _ => solve_rng
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       | |- forall st2, _ => intros * TR; eapply KONT; eapply populate_ret_pre; [exact MUN | exact WM |];
                             eapply tail_to_populate; try eassumption; try (first [unboxed TSP | rewrite RBE; exact AZU1 | atop_facts; exact CEIL]);
                             unfold K_NUM_CLASSES, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
                             clear -MU MUX MUM NF MFA HC KM LO SZ SP1 SP2 SP3 T0 T1 TIC TB; lia
       end;
      unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
      clear KONT; first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM REQ KM LO HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC CXI TB; lia]
    | cbv beta; intros ms' H; rewrite populate_unfold; cbv zeta; fold S mu au; fold total;
      replace (total <=? mu) with true by (symmetry; apply Z.leb_le; exact KM); exact H ]
  | ]
  end.
  step.                                                        (* [comment removed for export] *)
  step. zstep.                                                 (* [comment removed for export] *)
  (* [comment removed for export] *)
  step. if_cases K31; zify_cond K31.                           (* [comment removed for export] *)
  1: step.                                                     (* [comment removed for export] *)
  1: setreg 21 (Z_to_bv 64 S) ltac:(subst S; rewrite K31; reflexivity).
  2: step; step; if_cases K16; zify_cond K16.                  (* [comment removed for export] *)
  2: do 9 zstep.                                               (* [comment removed for export] *)
  2: setreg 21 (Z_to_bv 64 S) ltac:(subst S; symmetry; apply size_formula; clear -K16 K31 HC; lia).
  3: zstep.                                                    (* [comment removed for export] *)
  3: setreg 21 (Z_to_bv 64 S) ltac:(subst S; unfold size_of_class; replace (c <=? 16) with true by (symmetry; apply Z.leb_le; clear -K16; lia);
                                   rewrite Z.shiftl_mul_pow2 by (clear; lia); f_equal; clear; lia).
  all: step; step.                                             (* [comment removed for export] *)
  all: zstep; zstep; zstep.                                    (* [comment removed for export] *)
  all: setreg 19 (Z_to_bv 64 total) ltac:(subst total; apply Z_to_bv_eqm; clear -REQ SZ MU MUX; Z.div_mod_to_equations; nia).
  all: setreg 18 (Z_to_bv 64 (al_space_beg L + c * 4294967296)) ltac:(apply Z_to_bv_eqm; rewrite Z.shiftl_mul_pow2 by (clear; lia); clear; Z.div_mod_to_equations; lia).
  all: step; if_cases KM; zify_cond KM; rewrite ?unsigned_lit in KM by (clear -MU MUX TOTB; lia).   (* [comment removed for export] *)
  - apply MAPK. exact KM.
  - step. apply TAILK. exact KM.                               (* [comment removed for export] *)
  - apply TAILK. exact KM.
  - apply MAPK. exact KM.
  - apply MAPK. exact KM.
  - step. apply TAILK. exact KM.                               (* [comment removed for export] *)
Qed.
End CANSEC2.
