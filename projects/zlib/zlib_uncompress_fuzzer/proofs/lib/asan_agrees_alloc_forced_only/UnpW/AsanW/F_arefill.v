(* reloc-zl14c *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg AProto ABase AKit AKit2 ARep ARepKit ARepFrame ARefill_iface RT_stubs F_apoison F_acache F_aalloc3 F_ammap F_aensure F_apopulate F_agetfrom.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_arefill () := KReplay.lz_vm "#%KgC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4LibA5ExecF9footprintI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I:!u:sUnpW5AsanW5ABase7alayout00I45stdpp9bitvector;definitions2bv00K!t{=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!wl<6option00!sH25Logic2eq00C56Stdlib6ZArith6BinInt1Z6to_nat!sF<3sub!vP>Z02!tC83and!tD>2leC!y+~9F_arefill8arec_hdr!u:@1!|ut3Lib3Mem7mem_inv!ud~W4AImg5asegsC!|y~!|y%4sclr!t5~!t5'al_!zS>add!wyx8RunConst4ATOP!#6{~3rng!ve~!ve'iclr!u=~F4evtFI!#5@9?!s<2>Riscv!sE+=machine_state!#4l;x00!xZx6MState2MS!t,x5Frame3mkRC!#:2?7Z_to_bvK!#8+B2!tut6Common8PropExec7seg_rom!v-~5munch!#8J~!#8J+4ic_W!uB~5wmono!|luSpec8AsanCtrl:max_cached!t8~Ctrl=size_of_clas!#9@~W4ARep;a!uL$_addr!#87<mulK!#Es?1!{|{7RunDraw:atop_rangeC4!tu&9micromega;ZifyClasses7rew_iff!uD>ax!sjB5mkrel!#C4<of_natC!#6$67iff_sym!sc34Znat5Nat2Z7inj_iffK!#DV:1!tmEapp!sK68ZifyInst@!tp%_!#E,$_eq!uB<8max_spec!#8F8or!#Dn?t!y,<4list02I!ts5:ZM!uK,!sw$!yF$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!#Fc?3!|WA2!u{N1!wCB!#Kq<!sF%!w776VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!wUC7!sQ'0C!su;5eK!#Ru/!u|3uni!t\?4kind01!t|F6!sJF5!sJF4K!ulL1!zE>5PExpr!sI8!st13Op2!tg8!sp24!sIE2K!w,A!t[J!sMJ3!vkF3!y-<8B!sJ&!sH6!|{-CZ!sT$Checker_sou!yc?bool!#W}-!sF81!t@A=!t@0!sR6!|S&4find!#9X=8inj_succ!sJ>9is_nonneg!#B{}:munch_refl!vX=prod!vX?!sF$1!tt~:wmono!tt$!t4x4Step8rw_cellsI!u?xCells4cell00K!t0~!t0$2!t0~!t0%1!#B;78eq_ind_r!#NC~!#NC$v_sltiu!#PD@9bv_signedK!#cxC1!sqAD!#Q7%_obligation_1!#FB<b2z!sC=ltb!t;A;bv_un!u0%!#RvAbv_wrap!wU86!wU%!|Bx7ZBridgeBinr64!t|+_lit!t>~ge6zr_lit!#;7D7!wF=pow!tr~ge;!z[&_b2z!#iV@3Sem5alu64K!sN@5Instr5aluop05!#jRH4sext!}?~!}?%9alu!}A&!#T#sLibA5StepF<sf_evtF_step!vIHinstr08K!vIItree02!sSO1!#\xC1C!#a#X:fetch_word!#@<A2!t0Z8is_ecallI!vhM0!z3BDecodeC:d!s-$_any!|qx8!x}$ast8sf_congTK!uzY>!#e,&result!x>4!#6@$4Tru!xZ$!}SL!#;_<trans!}F~!}F%8alu_addi!#A`|D!#8;'!#;Z&!#n#v!uO35!t5y!uL+F!uL7!#@X~!#@X&!ww&!#5+M:!tc~!tc%6v_slli!#_H<shift!#_h=modulo!wtx!#nP%A!#?Y-_wrap!}\N!$#]I4z!#<1~!#<1&!}i$slli!xqN9!#@O~e;!{i'eqm!#bx<ltb!#bx6!#:D+8BoolSpec!#c&=>pow_po!#RJ&I!#7+<!sj=:pow!#S2&!#DF49SatDivModCZ_mod!sP&!sW'!s{;7div_mod!#7v73no!#|f=div!sC<=mod!uf$bou!#Uz4!sM1neg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!yOw9LiaTuning9zify_doneK!#YA?!#dX/3!#\DC!#f[%5!sOK7!#\oE7!#JcD3!sIE5!zq85Fals!zr?9mod_smal!#6C<?!#6c$_mul_pow2!#8D~!#8D&addi!#E+Zstore_ok!sfZ<write_to_mem!sjK6BvBase=Z_to_le_bytes!#N2Elow32!{qx3Mem2wa!t&|3le4!yl=add_assoc!#D,}!#^g&_!x_'_a!#3\x!#\_$7cell!t1~lls5csize!vQ}>!vH%!z[$_4'!#Zq@6!#Gw~!#Gw,9b_adds!#8az!#Nh'=sf!y@&goa!$$6,5Lists7ListDef6Forall!$16u!$6F,6acc_in!t1z!ug$=rng_acc_litZ'!udC!#xQ,!sG90!#DBM7!sRHmsize03!xb~ast@sf_install!xj%I!#79C4core!ufC!sO,1!u7~ast7sf!#n-x!yA-Beff_fp!|'&intro!utE3eff!usv!te-;sf!{#$conv!$/i8f_equal!#hB;sym!#6J}!#9u'!#GA$!#8d|:!#;+%!#8i~pD!$L%%!xt&c!#@O$!t=|A!#=S3!v_~6!uD~!uD$!xz,write!uA~8cell_up!z-y3TacA!wW%lb_of!{A&!#h0;length!tY~!tY$u!tY-!t9{5dfact!t,|?!|d&tx!#6^%!t7{4ib!$3R$!#V'6an!$%Vz!va$ib!}}{3Tac9!va+!t1|6wds_okI!v@|wdesc!$&Vy!t/-!xR}>!$0v$!#S$$w!#;;yFrame;!$0:$!t8$!#D~M4!uqy!#RN$8!t'x!#F'/!{K$8_direc!#L~~!#L~%addr_ztobv!t:~ast6!t:$2C3!#Q#$7tactics<!#CH%_help!$U}~9ARep!yn%!#=>$frame!#`&E!$8]~=disjoint_from!#MwM5!sRG;branch_cond!#~B<!#m~06bv_eqb!xz~!#{x,!#MP~ast<sf_!uy&pc!#jB<eqb!#sD<eqb_eq!$S+A;!$U_%_re!|Tu!$wg-evtF!#iH%!#=t52ex0!$7o<7eqb_neq!to~!to&mono!$a$~!$a$+@!#:'$cons!$$cy!#:,3!t5%!yF>_d!#t636Specif7sum!$I2$!v<~!v<-Cic_W_!#3i'below!#h_D2w!$kE~e6w0!$<Hw!$B55divu!ugF7mul_div!#?JHulop06!u5~!u5&w!u5%!#8bMC!#8bS5!#8bLltu!tYN!#`b~!#^Q%btgt!|U~!|U-5mc_3!#6V=add_0_!$iJ<6ltb_l!t{~!t{/;!{]&!|r$!#;9;le!#;9=leb_le!sc=od!#~k<!$0\$r!xmx!$G^-div!vn~!vn-6mc_mid!#>?'!ug&:!s,%_dec;Z_lt_le_dec!#bf79False_in!$'G85proj2!uD~!uD2!#w[>!zi$!$o^7!$-9/div!$-90!$%BJ1!#66~!$8='r!$4-I!$6?$7!tb~!tb%!$5l$rli!t8~!t8%5v_sll!}4~ge9zr_!~Cz!$?67!uFw!yK8a!yKO8!yK~!yK0a!yK~!yK,a!$7f=4la!$Yo~dge:zr_mod_any!wIN:!z>~!z>-and!#7B~!#7B+!%&m$f!#Vt$!#8^~!#8^1bi!#7eK!$9:>3Pol!$wR7!sG03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* [comment removed for export] *)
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
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; first [left; fp_cheap8 | right; fp_find8c | right; fp_find8] | ]); apply Forall_nil.
(* [comment removed for export] *)
Local Ltac transport_after_call segs m m' MU WM ::=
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
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; slia ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = bv_unsigned _ + _ |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.
Local Ltac band_lin :=      (* [comment removed for export] *)
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.


Local Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
(* [comment removed for export] *)
Local Ltac refresh H := let X := fresh in pose proof H as X; clear H; rename X into H.

Section CANSEC1. Context {rc : runConstT}.
Definition refill_entry := 0x41fd8.
End CANSEC1.
Notation REFILL_STACK := 672 (only parsing).   (* [comment removed for export] *)    (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
Lemma v_divuw_lit : forall x y, 0 <= x < 2^31 -> 0 < y < 2^31 -> v_divuw (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x / y).
Proof.
  intros x y Hx Hy. unfold v_divuw. rewrite !unsigned_lit by lia.
  unfold bv_wrap, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296. replace (Z.of_N (32 - 1)) with 31 by reflexivity.
  change (2^31) with 2147483648 in *.
  rewrite (Z.mod_small y) by lia. replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite (Z.mod_small x) by lia. f_equal.
  assert (B : 0 <= x / y <= x) by (Z.div_mod_to_equations; nia).
  Z.div_mod_to_equations. nia.
Qed.

(* [comment removed for export] *)
Definition arec_hdr (L : alayout) (m : amem) (j cnt mc cs : Z) : Prop :=
  rw_cells asegs m (acache_addr L j) [C4 (Z_to_bv 64 cnt); C4 (Z_to_bv 64 mc); C8 (Z_to_bv 64 cs)].

End CANSEC2.
Ltac zfact := first [ split; zfact | vm_compute; first [reflexivity | discriminate | intros ?; discriminate] ].
Section CANSEC3. Context {rc : runConstT}.
Lemma mc_le4 : forall i, 1 <= i <= 4 -> max_cached i = 16 /\ 8 <= 1024 / (32 * i).
Proof.
  intros i Hi. assert (E : i = 1 \/ i = 2 \/ i = 3 \/ i = 4) by lia.
  repeat (destruct E as [->|E]; [zfact|]). subst; zfact.
Qed.
Lemma mc_mid : forall i, 5 <= i <= 16 -> max_cached i = 2 * (1024 / (32 * i)) /\ 1 <= 1024 / (32 * i) < 8.
Proof.
  intros i Hi. assert (E : i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16) by lia.
  repeat (destruct E as [->|E]; [zfact|]). subst; zfact.
Qed.
Lemma mc_big : forall i, 17 <= i <= 30 -> max_cached i = 2 /\ 768 <= size_of_class i <= 65536 /\ 1024 / size_of_class i <= 1.
Proof.
  intros i Hi. assert (E : i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i = 22 \/ i = 23 \/ i = 24 \/ i = 25 \/ i = 26 \/ i = 27 \/ i = 28 \/ i = 29 \/ i = 30) by lia.
  repeat (destruct E as [->|E]; [zfact|]). subst; zfact.
Qed.
Lemma mc_31 : max_cached 31 = 16. Proof. vm_compute. reflexivity. Qed.

Lemma size_formula2 : forall i, 17 <= i <= 30 ->
  Z_to_bv 64 (Z.land ((Z.shiftr (bv_signed (Z_to_bv 64 (Z.shiftl i 63))) 63) mod 18446744073709551616)
                     (Z.shiftr ((Z.shiftl 512 ((Z.shiftr (i - 16) 1) mod 64)) mod 18446744073709551616) 1)
              + Z.shiftl 512 ((Z.shiftr (i - 16) 1) mod 64)) = Z_to_bv 64 (size_of_class i).
Proof.
  intros i Hi.
  assert (E : i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i = 22 \/ i = 23 \/ i = 24 \/ i = 25 \/ i = 26 \/ i = 27 \/ i = 28 \/ i = 29 \/ i = 30) by lia.
  repeat (destruct E as [->|E]; [apply f_equal; vm_compute; reflexivity|]). subst. apply f_equal. vm_compute. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Fixpoint ic_W (L : alayout) (i : Z) (d : nat) : list (Z * Z) :=
  match d with O => [] | Datatypes.S d' => (acache_addr L i + 4, acache_addr L i + 16) :: ic_W L (i + 1) d' end.

Lemma munch_cons_trans : forall p W m m1 m', munch [p] m m1 -> munch W m1 m' -> munch (p :: W) m m'.
Proof.
  intros [lo hi] W m m1 m' A B. eapply munch_trans; [eapply munch_weaken; [| exact A] | eapply munch_weaken; [| exact B]];
    unfold sub_fp; intros x Hx; cbn [outside] in *; tauto.
Qed.

Lemma ic_W_disjoint_below : forall L i d A n, A + n <= acache_addr L i + 4 -> disjoint_from (ic_W L i d) A n.
Proof.
  intros L i d. revert i. induction d as [|d IH]; intros i A n H; cbn [ic_W disjoint_from]; [exact I|].
  split; [unfold acache_addr in *; lia|]. apply IH. unfold acache_addr in *; lia.
Qed.

Lemma ic_W_disjoint_gen : forall L i d A n, (A + n <= acache_addr L i + 4 \/ al_t L + 2768 <= A) -> i + Z.of_nat d <= 32 -> 1 <= i ->
  disjoint_from (ic_W L i d) A n.
Proof.
  intros L i d. revert i. induction d as [|d IH]; intros i A n H Hd Hi; cbn [ic_W disjoint_from]; [exact I|].
  split; [unfold acache_addr in *; lia|]. apply IH; unfold acache_addr in *; lia.
Qed.

Lemma ic_W_disjoint_chunks : forall L i d c, disjoint_from (ic_W L i d) (acache_addr L c + 16) 64.
Proof.
  intros L i d. revert i. induction d as [|d IH]; intros i c; cbn [ic_W disjoint_from]; [exact I|].
  split; [unfold acache_addr; lia|]. apply IH.
Qed.

(* [comment removed for export] *)
End CANSEC3.
Ltac icdj tac := cbn [disjoint_from cells_size csize Nat.add length]; split; [tac | first [apply ic_W_disjoint_chunks | apply ic_W_disjoint_gen; [tac | clear; cbn; lia | clear; lia]]].

Section CANSEC4. Context {rc : runConstT}.
Lemma ic_W_outside : forall L i d x, (x < acache_addr L i + 4 \/ al_t L + 2768 <= x) -> i + Z.of_nat d <= 32 -> 1 <= i -> outside (ic_W L i d) x.
Proof.
  intros L i d. revert i. induction d as [|d IH]; intros i x Hx Hd Hi; cbn [ic_W outside]; [exact I|].
  split; [unfold acache_addr in *; lia|]. apply IH; unfold acache_addr in *; lia.
Qed.

Lemma initcache_loop_spec : forall RNG (d : nat) (i : Z) (L : alayout) (cnt : Z -> Z)
    ra sp gp tp s0 s1 a0 a2 a4 t3 t4 t5 t6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (F : bvmap 5 word) fc (m : amem),
  d = Z.to_nat (32 - i) -> 1 <= i <= 31 ->
  (forall j, i <= j <= 31 -> arec_hdr L m j (cnt j) 0 0) ->
  mem_inv asegs m -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  rng RNG (al_t L) 4096 ->
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  evtF asegs RNG (fun ms' => exists a1' a3' a5' t3' t4' t5' m',
      ms' = MS (mkR ra sp gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) s0 s1 a0 a1' a2 a3' a4 a5' (Z_to_bv 64 15) (Z_to_bv 64 1024)
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6) F (Z_to_bv 64 0x420d0) fc None m' (seg_rom asegs)
      /\ munch (ic_W L i d) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ (forall j, i <= j <= 31 -> arec_hdr L m' j (cnt j) (max_cached j) (size_of_class j)))
    (MS (mkR ra sp gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) s0 s1 a0 (Z_to_bv 64 (acache_addr L i + 8)) a2 (Z_to_bv 64 (32 * i)) a4
             (Z_to_bv 64 (i - 16)) (Z_to_bv 64 15) (Z_to_bv 64 1024) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4207c) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_arefill ()) [] "#;\-p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4g0000g001VS10g0025Q!s-%VS11g0034S12Q11Q11pB1!sR%4`S13g005CS14g005aS15Q!s%1g006FS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=Q!s%dg006kQ!t\$7WS1>!tS$!tK&?O1S1@Q1=O2S1AQ13Q14Q!tR%BO1S1C!sf%8<S1D!sD'8!sa%EO!ul&S1Fg008^S1GQ10fMg0098S1Hg009XS1Ig00:5S1J!s~&KfLO2O1S1LO3S1Mg00:SS1Ng00:nS1OQ1J!tl$fMO2Q1OfM!s7$>!s%-!u1&PO1S1QO1S1RO1S1SO2O2S1T!wV$NQ1OfOf0!si%0Q1SO2S1UO2g00;JS1VfOf4f1fNf1O1g00=9S1WQ1WO6!uI%i201jpB1120S1Xg00=WS1Yg00?8S1Zf3O2S1[g00@_g00BFS1\fOO1!tx$!x[3Q!x;%]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO2S1dQ1Og00CmS1eQ1\fPO1Q1c!u&$DJS1fp,2rcO1O2S1gg00EmS1hfUQ1\fQ!sP%3g00GMQ1\fR!sa&S1ig00I4S1jQ1ZfWg00JUS1kg00K\S1l!y:'!s/SF!s%$NQ1GQ1kf7g00L6S1mg00MUS1nfYfXfWfVg00O4S1oQ1<!v:$!{G$pO2S1qQ!s<,>!yi$S1rO1S1sO2S1t!sD-!vM$uO2S1vfUfTfSf6fRf5fQf4!sL-!xv$wO2S1x!s<-!w+$yO2S1zfLfKfJfIfHfGfFfEfDfCf3f2f1fMOOfB!s\-!x&/>!s+'>!xE4>!uF&{O1!s$'S1|O1S1}!s2%~!s?,O1S20O2S21fAg00OZS22Q1=O1S23f0g00P<S24Q1ZO1O7O3S25Q!{x$QeS26g00SFS27f[f\f]O3f@f0O3!sG%U1S28Q1Z!s:+Q1YQ1Zf!t;$9!{r,]!{r%UO2Q1Vf]!un$\!{c&VRS2:!s2&X<S2;f1O1!{p'!{k%!|j$2<O2O2i212m'pB0121O2i223t5!s5%!sC$33t4!s5%3O2i243t3!s5%4O2i253a!sS&5O2i263a!sD&6O2i273a1!s5%7O2i283ms!s5%8S2=Q1mQ1nfQfPfOfNQ1qQ1tQ1vfMfLfK!x+'eg00YiS2>fSfTO2!x=$8O1S2?O2O2fJ!sN%g00[VS2@Q1KfT!s?$I!sg'IfTQ1pO2O2Q1xQ1z!y=$BfAf@f?f>f=f<f;!yY'OOf:!yM4>!s%15Q1|!xm%AO1S2BO1S2CO1S2D!y/,EO2S2Ff9Q23f8Q!xu+S2GO4!wK+!s+Ji291m!wz$9i2:2fc!s2$:i2;1F!s1$;i2<3s11!s3$<i2=3s1!xS%=i2>2s9!s2$>i2?2s8!s2$?i2@2s7!s2$@i2A2s6!s2$Ai2B2s5!s2$Bi2C2s4!s2$Ci2D2s3!s2$Di2E2s2!s2$Ei2F2t!sb%Fi2G2t!sb%Gi2H2t!sb%Hi2I2t!sb%Ii2J2a!s>%Ji2K2a!sn%Ki2L2a!u&%Li2M2s!uC%Mi2N2s!s>%Ni2O2tp!s2$Oi2P2g!s2%Pi2Q2s!s2%Qi2R2ra!s2$Ri2S3cnt!s3$Si2T1L!s1$Ti2U1i!s1$US2Hi2V1d!zP$V!|i$!#>;/!#<d1!s%[AQ1CQ1FQ1G!#?S$\3S2IQ1LO3S2JQ1TQ1XQ1[Q1dQ1gQ1hfT!#8O-Q1ig00\RS2K!#8|%!~^%!#:89!s%V>!s%:!sA>!s%%RO1S2LO1S2M!{]%NO1S2O!{m,PO1S2Q!#62-!s$YQ!#;p,!uq$!s5'!u{~!u{&>Q2QO1S2R!tb3S2SO1!s$R2O2S2Tg00^=S2U!x~%Q2IQ1HQ1IQ1KfUO2S2VO1S2WO3!sF$1Q1Wg00^dS2XQ1WQ2VO2S2YO3S2Zg00_AS2[Q10!sO$GQ10O1g00_fS2\!se%O1!sD$0g00`!z@%1Q2\f1O!s,$0O1!t6&0f1f0O3g00`c!s1$2O3i2W1y!|&$Wi2X1x!s1$XS2]!u&$Wg00aFS2^!ts%O2S2_Q2W!t/$XQ1Wf0O2!sX'`Q!uL%ag00a`S2b!sZ$!u+%1!uu$1f0!sS%Q2\Q2`g00bES2cQ2V!s%$!t3$2VO2O<S2dO<f8O4Q!ux$c2S2eQ1W!v`&!v=$fO2g00cTS2g!#<B$cnS2h!v]$fO2!u|'X!s7'S2iQ2fO3O2!|i&2f!uG$!sO'iQ1WO3O2O2!s[&!t9%!ui$jO2S2kQ11p-0!s%%!uK%g00dJS2lg00djS2mg00eVS2ng00fBS2o!sI%fkS2p!t2$IO2S2qQ!s?'gTS2r!s1%h=S2s!s1&^S2t!#GT$2S2uQ!sb$g00i<S2vQ2vQ2IO!zY$wO2S2xO3S2yQ!sn$Q!sT'!sL+2S2zO3S2{O3!xe$i[S2|!vV$jGS2}Q2mO1!s?$jgS2~!s5$g00kGS3!uX$!s+$g00keS31Q11f2O2S32f2g00lCS33!z:$O4f1Q!s2+g00laS34!s5$g00m?S35g00mcS36!s;'nNS37g00nmS38Q38g00oMS39g00omS3:Q!sQ&Q37Q!sG$Q39g010QS3;!sB:15S3<!sB;YS3=!uA$12DS3>!{3+3?g012gS3@g013NS3A!um$!sG%KO2S3Bg0141S3C!s9$6O2S3DO3S3EO4g014TS3FO7Q!tH9Q!tC$Q!sb&7O2S3Gg0154S3HQ3EO4Q3FO7O7Q!uK9!s|BEg015[S3IQ3?!sq&S3Jg016BS3K!s`7f4O6S3L!tA$22Q38O1Q35!tIV?Q3HQ3G!tD&!srD!uT:!tr95O6S3M!tOBDQ3I!wm'SO2S3N!ux+OO7S3P!tb,!t496O6S3QO8O8O8g016f!sL,9O2S3Rg017Hf0f2Q2^g018:S3Sg018ZS3TO2S3UQ1GQ!s9$9:f0f2O2Q3TO3dg019f!yv%f1O3O4S3Vi2Y4__ffpB212Yi2Z8__varmap!s8$Zi2[5__wit!s5$[i2\4__x1pB012\i2]4__x!#6d$]i2^4__p!sB%^i2_4__p!sB%_i2`4__p3!s4$`!#4Y1Q2gQ1NQ!#5w$!#51$0O2S3!#5X'f1Q3W!#5u,3W!|1$f2!#G{$!#:D%f2O3Q1Nf5Q1Of2!wC&XO2f7!#FX712\!s+$]!s+$^!s+$_!s+$`f0Q!#R;$[Q1kQ!#R1k!#K5%^f]f\f[!#K5+ZfYfXf6fWf5fVf4!#JD%!#K\%!#KS$!#Pu%!#Pk$ROOfGQ21fFQ23f0!#IU+!#Nl$26Q27f`faQ2IO3fE!#O+&!#O;$!s5$S3Y!s8$!#O4,b!#O4/b!t7$a!#==$:!s,%!#O&9O2!#<U%1!s-&!s6'3!s-&4!s-&5!s-&6!s-&7!s-&8!v6&V!#T:$!v6,RfQfP!#NE'Q2>fXfYO2Q!#N8%O!sA&!#N3$Y!s:$N!#N3+Y!#N30!#TT0!#N=$!vy&OOf?Q2Ff>Q23f=!vm-4Q!#\&,Y!zL-1WO3S3Zf1fYf2f3f;O8i2a7__arith!|9$ai2b3z12!s3$bi2c3H!s3&ci2d3HD0!s3$di2e1H!s1$ei2f3TIC!v3$fi2g2RT!s2$gi2h2T!|f%hi2i2T!#@9$ii2j2MI!s2$ji2k4RECS!s4$ki2l1!s?%li2m2HD!s2$m!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!tk%!st%E!s+$F!s+$G!s+$H!s+$!tF%J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!u5%!um%UQ10Q2H!za$!#M+~!#G+%vfNO1Q1LO3!#M$5V!#M$1Q!#L{+2Tf6fUQ!#Gu+vfWO1Q!#Gg-eQ2\!s;$!yb&O2Q2YO3S3[Q!#Gc2Q!#G^,2]!ss'!sk$f0!sf,S3\!vB$XS3]!t'&O1Q2b!#H:$!#6U&vQ2\Q2\Q3]g01:ES3^fW!tY'!#FP%!sa%2O<Q2WQ2aQ!#FZ'3[g01:iS3_fXO1!{o$!sb$X!u5%e!s5$jO2!#7c/!s7$!#F3%kQ2j!#FQ-j!#FQ/k!#FQ8X!}h%1!#8j%!#D5%Q!#D-%Q!#Cp$!uv$`Q!#CN%!#=qh3O6S3aQ!#=9$b!#=9+!#A4V!#>@$D!#?i&3OO7O8Q3RQ3V!#<U$!#<I$!#<@$!x5$!x;%^!#;X&Nf1!#70%NQ1Of!uh$!s/$!#:s%cO2!#:e3^f0!#4\-ZO2fZf<O3!#4;$!#44$!#4,&n4cstr!s4$n!#44$!#8D$Tf9fUfSfUO1Q!#i2%!y>&1e!s%$\!sA%!#cW:!#jd$3dO1S3e!#Q%$S3f!s,%gO2Q2@fV!sd4?O1S3h!sT'iO1S3jO2O2S3k!yE,>fUfVO2Q3kO3g01;NS3lQ2lg01=4S3m!{W%O2S3ng01=TS3o!{j&!#9-$VfWO2S3p!tK$7O1S3qO2Q1eQ3p!#8t$4Q2}Q3nO1S3rO3S3sf;O2Q26Q3sf;f;!tC$>4Q1Zf<O2S3t!#<;%<f<O3S3u!t8$=!#>+&O!#?s$2S3v!#?q$2?O2S3wO2S3x!uH'@!v#'!vS&y!{n$!x+&!|#$S3zQ2:f]O1O3S3{g01?ZS3|Q1Zf2Q2>f]f^O2!u{%A=S3}g01B_S3~!#;I$f\f^!~8$1Q2lQ3}Q!s?'!#J|$40O1S4!sB&g01DAS42Q!s<%3!v'$}!tF$44O3S45O3O4S46Q!#>m&Q1ef`!#4=+!#>z/`f5f1f_f1!y\,!#>r-S47!#gw%4O2S48Q26!tT$nQ!w{2`faO2S49Q!ws'49!ws'3rO3fEf5O3S4:!wR&Ff6O3S4;g01EcS4<Q1=g01FAS4=!v0&9O2S4>g01GjS4?Q14Q15Q!zl$4@O1S4Ag01HRS4BQ4A!uR'g01I5S4C!s9-O2O3S4D!#4X$=!x>$=f0!#g,&1IhS4Eg01JES4Ff:!s\-1S4GO2S4HO3i2o1b!~S$oS4IQ!t|$!we&4EQ4Fg01JbS4J!s7$>O2g01KL!#g<&!#8P$4KO2!s/%LQ4I!}^'!#9W'!#9q%!s6%Q4KO3S4MdQ4Mg01L2S4N!sE/!#9v%!tQ0Q!tL%!vY%;O2S4O!xW%!t,%!sO,f;!uZ1PO2S4QO3i2p1z!uZ$p!uW$1f:!t78!#:v-!t&$4QO!#JG$p!uL$=Q4HO2!t]0:O2S4RO2S4Sg01LNS4Tf:g01N>S4Uf:!#<{/fO1!#]v+dO2S4VO1S4!#=52f!#=50XQ1WQ4V!xZ%X!#==EfO1Q!#<z$f!#<zAQ3^ff!tA'!#<u'f!#<u%4WQ2`Q4V!si&!#]<@Q2cQ4VQ4!#]7&!u#$<O<fGO4Q4XQ3_fg!#=S-g!#=S,!v/%fO2S4Y!#=]14!#Fj'!v#'YO2S4ZQ4Y!#=h,4Y!#=h-4Z!#=h8g!#=h%!tD$!#55%>!t>0!s;-!tB,!s;,S4[f>!tE,f>!{K44[!s9+!tN,!sg&?!tK%!#?26!#?$[!#V~B!#>;,S4\!#V,L2?O2S4]!#Yr'S4^!#?oB!t,G@g01ObS4_Q!#\-'3yO2S4`Q1<O3S4a!t@-b!#@8BQ!#8Q+W!$%C+!#NQ$!s?,1O2S4cQ2hf1g01PES4dQ3y!w\$;O1S4eO2S4fO2O2S4g!#@Z-f0fAf>O2!#MZ&q3z1!#@R$qi2r3H!s3&r!#@_-!#@W0O2O6Q4Kf0O6i2s2H!#M~$s!#3~%4L!#4%/9!#4%0S4hO3eQ4=Q4!y}-g01Pb!s80O6g01RKS4ig01S3S4jQ4>g01S_S4kQ4A!t/$DO3S4lO3S4mg01TJQ4>Q4A!s>$O6!t]'mQ4hQ1=eO3g01V5S4nQ1Zfh!#Vvvifhfgff!#Sf+efdfcf6fbf5fa!#Vv'\f[!#W8%W!#TA&!#Vv%]OOfRQ21fQ!#Vv=kflQ2vfnO1O3fP!#Vz0!s5,!#Vw,m!#>{/m!t8$l!#Vw~!#Vw+S4oQ1nfaf`f_f^!v7,!#Z>%!#Vw,cfd!#Vw'S4pfZ!#Vz/dO2S4qO2S4rfY!#W$+dQ1pO2S4sO2S4t!v}&TfS!#X#$!#Z{+!sr';fd!zC%uQ4Rf9fUOO!$#E&!z9$!#s215Q2A!#G]%4v!#rA&S4wO2S4xfI!#~9/Q4BQ1B!sl$!sc'!#I0+!#t/:!sG+QO1S4yO1S4zO1S4!$,t,!tA%|!s71O1S4}Q4CQ1BQ4}!#<1$~g01W^S50Q4j!t[$@Q1JQ!s{$51!sR$!s7%|!|m$3!sI,!tQ&PO1S52!t&$53!sV-z!sV%S54Q4DO4S55Q3qQ1mg01XJS56Q1=Q!s+@g01Y7!$/^$57g01YdS58Q1=fUO2S59Q57O4S5:Q!s;$Q4tO2!s9$!s6&1vO2S5;!sw'7!s=%fO!sL&S5<!sQ'f_O2S5!tO2!sV'SO2S5>!sY&?!t:'pO2!sO3K!t#+@O4S5AO4S5B!sB&aO2S5C!u^7!sd&Q1z!se+D!s[&\O2S5E!t53M!sN+FO4S5G!sf'qO2S5H!u:9QO2S5I!s]&J!u:'rO2S5K!tW34R!t/+LO4O4O4Q23!wn=!u6+x!s]+M!tD&]O2S5N!tZ3N!sN+OO4S5P!s=&^O2S5Q!u59RO2S5R!s\&S!s;&ZO2S5T!u44u!t,&!u/$!sP%`O2S5U!u3>fTO2S5V!t/&W!s;&[O2S5X!sQ3L!u5+YO4S5Z!uu'tO2S5[!t,9PO2S5\!s]&]!s;&YO2S5^!u64H!u6-O4S5_O4S5`!#3r5>Q!#3`+O2S5a!#3]1O7Q2^Q1DQ1CO1S5b!t/$CQ4~O2S5c!#C#$5bg01ZFS5dQ1ZQ4!x1$cO3dQ2^!#nc$[HS5eO2S5fQ!#nv&[hS5gQ4~O1Q5e!sR&1DQ3mg01\hS5h!#UD$5iO1S5jQ58Q5iQ3oQ!s?$Q!~b$O4O2S5!#VA%5jg01]TS5l!s{&k!#ou$^ES5m!vy$=g01_lS5nQ1kQ1m!zJ=!wB7VO2S5o!wB&p!wt'!#8U&e!#8U$5qO2!#3C';Q5]O4Q!yH,W!s\1eQ2>fdfe!#9k'O2Q!x{%rO4S5s!tG&bO2S5t!tc1DQ5NQ!{^%uQ!}c,S!t/0!#:V$!w<$vO2O2S5w!y<4!#4s+x!}Z@MQ5QQ5<O4S5yQ!#58+?Q!{?4!#;/+eO1!v++!zB%zQ!#4j2:Q5EQ!#4/${Q!{],JQ!}H4f0O2S5|!t|&}!{?'fKQ5afJQ23f9!#@;,2i2t1tpB012tQ4iQ4jQ4RQ4lO3Q4Hf0O5g01a4S5~Q!#Bk&4oQ!|,$!{f4!#<EB!$C1:!s>/;!#;{'60!#<6361!s952!#<I%62O2O3S63Q50g01aPS64!#;~+3eO1S65!#;q+!sq$!#<I+!sA00!sA,4AQ1KQ!#X?%K!t0%6O4S67!#<G$!wj1B!w|-G!z+-J!{534q!st%2S68O2Q!#8E$S69!yl&_O4S6:!#@|8!s%$2BO1S6;O1S6<!v'+2S6=!#4@7!#48'63O2S6!#Pi%5bQ!#43$5aO2Q6>O3dQ!#3{&Q5gQ63!#3v-!#3^4!uy$O4O2S6?!#3^&Q5l!s^%6?!su$!#3T%Q!#3O8sQ!}d,!}S2|Q!|u6!{{/!{jBQ4Q!#7|06@!{h$6=!{h6!{c,64Q4rQ!#K{'66O3O3S6AQ68g01b<S6BQ1=Q6A!x9-!#]+$rO2S6C!xD&!sU&ZS6D!sv$A!sp$g01dDS6E!xl+6O5Q!|f1!xc$!x44!|fF>!|f:!s%%?O1S6F!|>%G!|Q5H!s95I!|d'I!{Z%JQ50Q!|_,w!|<-H!#Ez0!sA/G!#Ee%6K!#Ee$6L!|D7!s+5:!|>4s!#P|,2S6M!#91-<O4Q5=Q5AO4Q5CQ!|T/!#=[7!|A1N!|ABJO2S6O!|A26=O2Q6O!|A4J!|ABL!|A+P!|A0JO1Q6P!|AF!s+5pQ!#89%!#<5/rO4!|k=!vz15v!zt&O2S6Q!}-&S6R!vd%!|F'N!|FDtQ4lO3S6SQ6MQ!|6&S!|64tO2!x9/!sR$D!sc$!#Ub$Q6E!x\1!|3'!#i8%f3S6TQ4RQ4HO2S6U!uA$!#hB-Q1ef;Q4PO2S6VO2S6W!#dm%oS6X!#h%/1ef:!te'!ss$Y!uz%ZQ!sO8G!sD%[Q6X!#e_%6[O2Q6Zg01gZS6\Q4Gf:O2O6!uk-SQ!s|']Q6Ef:!s5%!#X>&6]Q6[O3e!s5'U!s5&!vp&!u[$3S6^g01iKS6_!un'!sg,^Q6[!#Y#$!#3M%i!#Xzvj!#X|$!#Ui+ffefdf6fcf5fb!#Xz']!#X|5!#Xz$^OOfSQ21fR!#Xz=lfmQ2vfoO1O3fQ!#Xz0!s5$S6`!#X}2n!#X}/n!t;$m!#X}~!#X},6a!}RF!|z2q!{c/!#F~6rO4S6bQ5tQ!}8C!#8d<!#WS-!#8g4!s>-4z!#8@+c!#8S4d!s95e!#8f&e!#8#$fg01k4S6g!#8k+!#W7-!si$!#8k+!sA0c!#8k&h!sD'!#XH&5!s?&iO4S6j!#9%5!v?%!#5376!#R/'!#>H&6W!#>H/!vq-!#B<5>Q!#B4$k!uk+2S6l!#5R3!#8q0fO2S6m!#8q2NO2Q6m!#8q3f!#8qAj!#8q'n!#8q/fO1Q6n!#8qW!v-0fWO2S6!#N]%6!z`41Iff!#N`$6!zj<J!#<W$!s~&!#=C32>feff!#Nj/FO4S6!{A$!#Nj&cO2S6!#Nj4!#MQ%6!xC/?!t/4@!#qb&6!#:Z-wQ!#L[&!#NY<=!|x$S6x!#P{0!#[92!t:&2;!#t7%!#X/-!u'2p!#Po'6y!#Ej,S!#OV;!#k1$!#zZ-6zO1S6{!t60O4S6|O4fLQ6lfKQ23f:!#<i<OQ4QO3Q6Wf0!#;t0k`S6}Q6WQ4JQ14!#}t$6~Q4BQ6~!tO'Q4C!s4-!}0$70O2S71O2S7!#}k7mHS73g01mhS74Q1ef<Q6{O2S75Q1!$Z`j!s%zbO1O1S76!s,%7!#582!s$oS78O1S79!s2%:!#A/-S7;O2S7<!#@%&!#~P$Q74Q6VQ4fO!#wL$!#~Y,73!#~V/2Q!sb+!#~T&!sN'!sk&!t>1O2S7=!#~t'6WO2S7>g01nHS7?Q6VO1!#?9'!sn,>!t?1=!#@7+!sJ/7!sE57!s5'4ig0206S7@Q6Wg020bS7A!z'$<Q70O3S7BO3S7Cg021MS7DQ6WQ70!#@n,7CQ7=!#@n/j!#@nvk!#@p$!#@n+gfffef6fdf5fc!#@n'^!#@p5!#@n$_OOfTQ21fS!#@n=mfnQ2vfpO1O3fR!#@n0!s5$S7E!#@n2o!#@n/o!t;$n!#@n~!#@n,7F!#5@/6sQ!#7W'!#7F16w!#5A875O2S7G!#<n4!#509!#\/N!sG'!#q637!#R,47!#R,&7!#R,$7Jg0237S7KQ7@!#@&57!#R2&54Q70O4S7!#Qo6!v/P7<!u|;!#?l2>Q!#?d/7M!#8M3!#?d/7JO2S7N!#?d2lO2Q7N!#?d27!#QWA7!#QW'7O!#?d-!s^$7O!#?deXO2S7P!#?d$7Q!#?d5g!#?d$7R!#?d:S!#<s/p!#?d5ffgO2S7S!#?g,OO4S7T!#n^'dO2S7!#n^1D!#>\'7V!x;-W!#?d8!t0$W!#?d'!#?aEUQ5JO4S7X!#Ar0!#qd2!#?a+g!#?a2!#Af16p!#Af'7Y!#?a,?!#@^;!#?a$=!#9~-ZO1S7[!#?a1O4fMQ7MfLQ23f;!#?^87@Q7GQ7BO3Q7<!#?^%g023cQ2:ffO1Q7;Q!$;]$2@Q!$Bn0<!t=$!#;$%1Q74f0Q4fO2S7\Q74!#:b%1ef=Q7[O2!#:i1S7]!sS$!#;E&g025L!#B,-g025nS7^Q2h!s=/!$IE-<O2Q6zO3Q7ZQ3SQ!sR%>!sR9!$6G+74!uA5@O2S7_O2S7`!u9&a!u90@Q4Ef!~#$!u=2!u:&f1Q2hf?!s>/<!vR&!sg'!sA,7:O2S7bQ!$2\+!v0&c!vm1!tu5AO2S7d!tD&Q7\!v['S7e!#?a&`!sh+f0!sj&!tP%A!tP2Q!t=$!wI/!$:'-!v/$f!$:-4@!ve,_f@!$9w,!uW/!sG'!s9+!$I0$7gQ7dQ11g026RQ3yQ4eO2S7h!$<N%3y!wx&W!s?$!$<d&!wT$i!$c,-S7j!sN&3yO2S7kg027:S7lg027V!t#%f1!uL$000i2u2Ha!uX$uS7mQ7kQ7l!t6'!t'$n!#<c,uS7og028:S7pQ1efD!wf/q!xk&!sb$7q!s1,!x?$r!s4'!w5$F!x_4sO2!u</Q7p!wc,E!wc3!uP%t!#Ds%!s~%tO2Q7n!t4,!sd+G!sd9u!uV&v!tG1g028kS7w!sf$s!w=%4f!}#$9LS7!$NJ&4f!$`_$7yO1S7z!xC'u!#6:%4fg029eS7{Q!t7&O2Q7v!yd%!t5&:BS7|!sE'Q7iQ!$;P&!u40H!u49}!u4&~!xy%7~!t3&!t+,iS80Q!sN&Q2h!u$&2S81!zs&4f!t70I!t788!ut%S8!{2$OQ83!sl$!t7-;PS84Q!sN&Q7y!v%'{!t%,J!t%95!x-&W!v3-<6S86Q!sA'!st,!tw-K!st97!sY%87!st'!#7Q$<\S88Q!sD&S89eQ89Q7wQ1efL!~R4!xL'7:!xL%8:O1S8;!s<&1e!%CL%!{W%8!#;o&7:Q7{Q8<!sk$O2Q74!s3,!t[+7|!s;'!}q&!{]$8=!xd01efN!t0/>!sL&?!s\%8?!s|&!sz&80Q!sI&!xr$:!xO&@!xO&7:!sz&O!sz/A!sz&B!x?&B!x?0Q84Q!sI&Q8:!x:,1efP!sl/C!sI%!x&,Q86Q!s<'!s_,!tM$Q!s_/D!sI&D!wm-Q88Q!s?&S8EeQ8E!$rL'!$rO+!s%/2lQ2mg02>ES8F!%#f$!$~q6vQ2wO1S8GO1S8HO2S8IO3S8J!sX1s!s+$tQ1!$YO&O2S8K!sm&8GO2S8LO3Q2qO3O3Q!t>,!%%/%!t>1!s%$8HO1S8MO1S8NO1S8OO1S8PO2S8QQ2x!sm+q!ss,8Q!t>'OO2S8RO3S8S!t:7!u%2>!s%~!s%;!%2bU!s$>S8TO1S8U!w=%V!vl38PO1S8WO1S8XO1S8YO2S8ZO3g02?1S8[!#;w$?ZS8!$K+$JQ!sq']!vp'NO2S8^O3!w>-2n!w>'[!s+$!sb'78!~k$2qO3S8_!sJ'L!sS98T!t7%`!u&08YO1S8aO1S8bO2S8cO3!s_'`Q8R!tU%O3Q2|!#Gz$!s$'!{:%!y$-!t;-!#57$d!se$!sE'^!s/'J!sQ'dQ2zO3S8e!ua0!sw,^!t$1d!v>'MO2S8fO3!zY'!v;+!z4+8e!z=1!|r'8XO2S8gO3S8hQ8f!uP4!$SF&!s=%!$SJ&!%0Y+!$kb%4O2S8if2!s5&6O2!%0Q$!sI-5O2S8jf3!%0f+S8kO4S8l!$T?C!%+?Y@!$RU%!#4C$m!$TJ&8n!$lV`!$UA$!%,A&S8o!$ms:8O6S8pO7O8S8q!%,iC!s=8g02@CS8r!tuU8mQ3H!%0V+O6S8s!tR,!s`>g02@gS8tQ!%2F+>!#8I'u!%-a&!#8\+vO3S8wQ3HQ!sZ$g02AJS8x!tR'!sh$3dO2S8yO3Q3GO3S8z!td'8!v5Y!xjG!$X-'!x\g!u~%5!uk+{!xl+|!wMB{!tZ0!x{%}!ulZ!xvW4a!xv2!xsHQ!x/%3GQ4`O3!xK+!s=&4a!v0'?O2S8~O3Q8{O3!xC+S90!uXD!%;W7!wiX8vQ3@Q8u!wY'9!%5y;9O6S92!%:<=!s]9:O6!$_UDHQ8v!tP+3!%:/c8u!uK$v!{&4!$c:r!vV-4!uw;;O6!tQ/!yNE4`Q3DO3S95!v7$!|<+96!%:>$!s$'!${dE]i2v4__x!#Tq$vi2w4__x4!s4$wi2x4__x5!s4$xi2y4__x6!s4$!%Iw$^!s+$_!s+$`i2z4__p!sb%z!#EvA!#IM,f4O2S97f7!#H0&S98Q8:g02AmS99!s:':!#K&+4!#K],!#K#&f7O2f5O2S9;!#Jp+iQ1NQ97Q2hf4!#Oe/S9<Q7yQ!t+'!t%&2@f7!#VE%!#QZ%f8!s|%!sy'S9=!#Wz46O2S9>f;O2Q1Nf<!#Y4%!ts,3S9!$fG$2hf7!u1/!uw'8O2S9@!$jt$!tW&Q3yf7O2S9Af8O3S9B!tN%!s+J!%<40v!s+$w!s+$x!s+$y!%$k$!s+$!%<L%!s+$zf0Q1Of!#d`$!s0%!t}-!uM$AfSO3Q2h!#L$%!sG-S9!#LK$S9!#L0%7{Q!s9&!#RJ%9D!#C/$9E!#Q@$9DfSQ74Q!s6&fAf5f6f;f<fBfCfPOA!$h~$!v30@O2S9F!#RM/RQ!#RM5!x]%3e!$iC$i2{3H11!s3${i2|3H1!$i8$|i2}2H9!s2$}i2~2H8!s2$~i302H7pB2130i312H6!s2$1i322H5!s2$2i332H4!s2$3i342H3!s2$4i352H2!s2$5i362H!tG$36i376__sat!s6%7i38!s6%!sR%8i39!s6%!sn%9i3:!s6%!t2%:i3;2z!u-$3;!tt$sQ7ag02BJS9GQ7`Q4fQ7fQ!#^f&!%CT0lQ2m!#IM3dQ2xO3S9HQ2q!#Eo%S9I!#H8,q!#Fk0!#F\&8LO3S9J!#FJ'S9K!#FI>2!%OV-S9L!#EiC!#:]s!#5z+MQ3L!#:B=MQ!#9Uf{!#9U9!#9>[95!sr'!sS@95!#AF1S9N!#8XJ!#7x/!%J#8!#5G%!~K$Of2!#5G$!$~0%!$$#,3S9P!#5G&2!#5G5!~%&!yN$Q!#Z9$9Q!#7F%S9R!#4{?!#4c%!#4W$C!#4+-S!tV&1fCO3fCf1f2f3O!}m$!%6i$!|C'O3O6Q73Q7b!se,g02BmS9T!s;-!$zz4!{$%!z{,!#>=E!xq+!wG:!v/&!tV+f!#4E$aS9U!$u#'1Q!#md5Q3T!#5G+!w%,!#5L'012ef0!%$5%!w~&?!#mn7W!sl&S9V!#lB$!#l{H!s]'!#lv5!#42,Q!#i}$!#_%$S9!#`c$!uk&9!si$!#im0D!t#,!#ie=C!tM-!#9H$X!#dX%!t#%XO!#i`9E!s_2!#>S/!t7'hQ7jQ7mQ7oQ!#i\%!sb$F!sb7Q!#iP'!#jl-!tk2Y!#?6'Q7{Q9Y!tD&Q74!s3,!#d5-!s;&!#ih>!t02Z!#f;$9[!|\&[!uO0Q80Q!sI&Q!#iS=!sz2\!sz&]!vv%9]!#d53!sI&!#iI;!sw2^!wj&!#d@/!s<'!#i?:!sj2_!sT%9_!#dK1!s?&S9`eQ9`!#i5+!se+!#hr1!zL$a!#hm/9a!z5&!w^$!s3'!w^0!s;%Q!#hb7!sx$b!|X&c!wN&c!{00!wN$!sI%Q!#hR7!sj$d!sj&e!w>&e!w>5!sI%!#hM5!sg$f!sD%!w-2f!sZ3!tC$Q!sZ&g!sD%9g!vv3!s?%S9heQ9h!#h:=Q!#h548^O3S9i!s=08KQ8I!#gR'S9j!#fA58g!sJ$!#`/5g!#_=&!u&$k!#h;8!t6%VQ!#b7-]Q9k!#cf9!#cK:!#c;1!$>/$9lO2!#c5-!s|'!#c5Ld!sZ$S9m!s='Q!s/&9i!sI,8L!s}+!#i}5!su18^!#bwWa!u?%Q!#bq5!u-1!tx,!#dM3!x8-!tK/!#eo-!yl$2qO3S9n!wg1KQ8g!#f''9k!tu38RO3S9oQ9H!w$2!z,98K!vv$Q9j!vR%8S!#i9<9!#>n$pQ2z!tO+!vO,Z!#hR'!v3+!#FY-O!#F]-!#e3D!#bxZQ!#b,I!#\#&uQ3?!#\8%!#a4L!#^hD!#\Xr91!#[1G!#Y'&!%oPY8u!#BZ/S9q!#IKgv!#Zo1r!#[}Y94!u5G!%?Y,!t6+!#[#V!#Zw$!#Zo$!#Zg$!#Z_/!#7x798Q!#Yf1WO2Q!#YP,9<Q!#XX'9>!#X@&f6!$1G,6!#El,!#XN%!#Ea,7!sN%9@Q1Of8!%@8&!#X5xf0!#WV/WO2S9s!#:u%t!#4P$7{Q!s9&!#WQ&t!#?W%!$,S%9t!#WQ%!s6%!#WQ3>!#I,$!vR&!#WG4!#EL5!#WB&!s+${!s+$|!s+$}!s+$~pB213!#UD$!#V-$!#U|$!#Vb%!s+$!#W-$!#W@$!#WR$8!s+$9!s+$:p!#V$0Q!#U{I!#UW'9K!#U`<!#6'$IQ9J!#6%,S9v!#Vg29H!#:$,q!sR+!#6Q;!#Usr9M!#3xG!#Uv+w!#3{=L!#3NJ!#V[;!#V5C!~W:!#Ttj9O!#O6&f1O3S9x!#Tr$2Q!#T`%1Nf4Q3wO2Q!#T6MQ1WfCO2Q9S!#S}%@!#S}>9V!~x/T!s6-Q!#RSC5e!#RSGn200212o000010211000!s'$i3<2b!|b%<!td$o!$E=%f8O6!%Vz%!$Ga'!s?$O!$Xr$Q4N!s@0!%Tb$1=!%z1%l!$VMvmflfkfj!$VM+!%JJ$6fff5fe!$VM'`f_!$VQ3!$VM$aOOfVQ21fU!$VM=ofpQ2vfrO1O3fT!$VM0!s5$S9yQ!$VM1q!$VM/q!t;$p!$VM~!$VM,9z!$P;N^!$P1$9{!$P15h!$P1$9|!ya,!{j$!$P1'?!$MC-6!$P16gfhO!$ho-<O4S9}!$P-'eO2S9~!tc1D!$O%':0!$P-,:!$P-8hO2S:1!$P-NCQ5SO4S:2!$R<0Q!$O182;fhO!$P-1!$R017Q!$R0':3!$P-,W!$Q';!$P-$!$a--!t01O4O4fNQ7MfMQ23f<!zW-!#sD$oQ3l!%hM57S!%hD'7S!%hD-S:4!%m1&:4!%m1$Q3tQ3u!$i8&2CVS:5!x%0hfiO2S:6!%[#$:7O2S:8Q4?Q4AQ!%h;+5Q15Q2OO1S:!$eW$::!%7,%::O2O3S:;O2S:<O2S:!~,%GQ1DQ1FO1S:>Q3SQ:>g02E>S:?Q1Zf>f0Q8H!y7&Fg02F>S:@f>f0g02GBS:AQ8HQ4JQ1Bg02H?S:B!#3{+jO1O2S:C!vm%S:DO3O2Q22!t=&En010!s#$20100!t1%Q:@f>g02HgS:F!uq&ifjO2S:GQ2\!$<8$:HO2O1S:Ig02JCS:JQ:CO1S:KO3S:L!#`h'oS:M!%$`1Q:7Q:!$T7$:Mg02K`S:NQ!vt$Q2t!%r5$:O!%fT-:6!x3+:7Q:OO2!#6\%!sD%G!sD$S:P!s7$GQ!vc'Q!v^%?!tH%f0O2S:Q!vi-Q:@f?Q:QQ!v`-Q!v[/k!v[%RO1S:!&a9$:T!v^$!vV=?Q!vQ+jfkO2S:UQ!vI%Q:JQ!sq%VO3S:WO2S:X!#d-'4<Q2~Q1EO1S:YQ:KQ:Y!uA=!ul$U!ul$O2S:Z!uJ5Zf0!tw9:XO3i3=1lpB013=Q4<Q3SQ3TQ3S!t>/f!uI1ZQ!u'%[!sy;!}9&2^!yU'!tw&:PO2S:\Q!y,%]O!#xa$FQ:LQ:]!x3&FQ:WQ!&'E$:>!tE%f0O2!tO,@!vr,kflO2S:^!vr-!wt+l!wt%_!$Tk%3i3>1o!u]$>Q2^!vc$XO2Q:[f0!#?R%s!vu&>Q:!{<$4g02LC!s8&G!%vm1fh!|[%O1Q45O3S:`!yK$1Q8HQ:\f;!%LI&}O1Q58Q3}Q4!t^$aO2S:b!~C&3}O1g02N2S:cQ!sh$O2Q:aO3e!se$!~G$!vB%0Q8Hg02OUS:dQ41O1S:e!sM'=Q:I!sM&=Q:\Q:IO3eO<O6Q:Dg02Q6!}B$O6Q!%~+$:G!#4_%f!|J$!uu-!yd+!$qT$:8O2!}Q&S:gQ6E!}a+6!zK6=Q:g!z82!s9$!|\;i!wf%!#92%S:i!|YB=!xe&:6!|P/h!xM%S:j!$rT%!td5=!td5=Q!t=;!sn$g02R_S:k!u{%!%A|+:;O3S:lO3S:mg02SDS:n!sG$A!sA$!v5'g02To!tK&m!x~$iO5S:oQ!ts/!s5$Q:>eO3g02V[S:pQ3!$iH$0O2S:qg02W<S:rfnO1Q3o!s@%!zX'S:sQ2}Q:qO1S:tg02X_S:ufnQ1\fiO1Q1cQ:PQ8HQ3qfG!y;$1!#62$3!&4@0l!%vC-jO2S:vO1S:w!%vC1l!%vC5:v!#:\$x!%vCElO!%vC&lO1!%vCCl!tA'!%vC'!~&$O<Q:wQ2`Q:v!%vCK:vQ:v!sn&!u#$<O<fMO4Q:xQ3_fm!%vC-m!uS%!%vC,lO2S:yO!%vC0!s7$!v;%!v#&yO2S:zQ:y!%vC,:y!#T`$!sO%:zQ!%vC7mO2S:{O2S:|!sv$!$cD+DO!%vI5D!tH0!s;,S:}fD!#Y/,!$a%,!tO'}!s9+!%vI3EO2!#Tt21!#k_9!$L_/jO2!#ga%!sB%L!#e|$:~!#gm8^!$KD%!#e[?!$S<'3!~}$!t-/9J!t-%;0!t-9R!#ij%!t-+!#Uu+S;1!$LI8!s+$8if5!$,2+f2Q!&Uz/!sO/j!sO0!$LW,O4S;2!$,iq!$=@87O6S;3!#W7A!$IK'7O1S;4O2S;5Q3HQ!&V%%BQ8uO3S;6!#dR`;6Q!&Tw/;7Q8pO7O7S;8!#dU_!$Ha/8O2S;9!t2+:!#eW`t!u/$9Q8v!#ia$;!$/;&S;;!$0~c!$Gj'!$Mq$D!%}'&gO2O3S;<!$Ar%!$Mz'3jO2S;=!z`%>!tW+?!#g;Zr!#g;F!&Vu+;@O7S;A!$2y`DQ3I!um'{!uN'qO2S;BO3S;CO!$3:F!w]&CQ;BO3!sw,!v`+1c!v`%!&&\&O7!#i7g!#]z6!#5P+g!&V2%!#hg$!#7W%2O2S;EO3S;F!#89';!$+A$S;Gf6O!sG$HQ97!#<-'f5!#74+f6O3S;I!s{,eQ1ef3Q!&A<&5!y&$!uc%J!#~`&!#7M%6O2!#j3%SO2S;KO2S;L!#8?%5Q1ef!#M+$S;!'-K$Q1eQ;M!#M?&f5!''&$;NO!$-'1!#j5W!#`I,!u@$3Q1WO3S;OQ!&ZK-!t\$PO2f3Q2\fsO1fqQ2>fp!s?%QQ1\fpO1f4f5f6fJfSO<!#a%+2q!s+$!&+><:g02ZIS;RQ:qQ!#A\$!&'F$2ZjS;S!s<,Q2l!s3$sQ:tO3!%6}'o!#_Vvpfofnfm!#_V+lfkfjf6fif5fh!#_V'cfb!&$'&!#_\'!#_V$dOOfYQ21fX!#_V=rfsQ2vfuO1O3fW!#_V0!s5$S;T!#_V2t!#_V/t!t;$s!#_V~!#_V,;!%v>7!s+57Q5E!#_S$;V!#]b21Ifk!#_S$;W!#_S:p!#^t'fO2S;X!t+4T!t+&Y!t+3:U!#M%$;ZO2S;[O2!#^@$;\!sx+hO2S;]!sx1DQ6tQ5WO4S;^!#_n+!%2j4!#_n$kO2S;_!#_n,!#^60:R!%6U3!vA6MQ7UQ5:O4S;`Q!#aN'9{!%1@,!#`+3k!#^z1!uH&gO2S;a!wN:X!vH&!%QU$?O4S;c!#`G+6p!%K;,!#`G6A!#`G?S;dfQQ7MfPQ23f?!%;zA5!s24!sD+!%<4-!s5-:9O1S;e!$n~,;f!$o=6!s$/S;g!%<H%;!#=E%hg02[KS;ig02\7!%q7+6FO1S;j!%<R+!t'$!%Uq8!tS$2O3Q:;O4S;k!%<j%!uv$!y5&!%K+02CO1S;l!tf+2S;m!vE$Q:W!~k,S;n!%<$/;!z\$oO!%<$07MO2Q;o!%<$2;h!%<$@!tt$O4O2S;pO!%<$,!s^$;pO3dg02\cS;qQ1Z!tb'f?Q!#S5$;[Q:lO3S;rQ8HQ:T!#Zk%5nQ3mg02^RS;sQ1FO2S;tQ3oQ!s4$g02_;S;u!zK7!z]8N!z]&v!#3,5l!#3,%w!#3,96pO4Q!{_+;b!~j4^!#kT,?!|?-iO2S;x!tZ1D!}F'!~^,!#m?4!~^%lO2S;y!~^=_!~^I9~!#5?$!#55';Y!#km,!~[4l!~[3!#4s1;V!#4s&!~=,7Q!#3U;!~=%B!~=@fR!xz&7M!s\&!#?~$zO3S;{fQQ23O5f0O!#9/&X!%B_%;nO2S;|f1g02_dS;}Q;|O1O;g02aJS;~Q:rfoO1!}Z$rQ:Sg02c9S<0Q;u!|`%;{!|9$O5O1g02caS<1fo!sR$ZQ8H!%l8%;r!w_,;ZQ:OO2S<2O2S<3Q:Z!sK6!#^J$;[O2!#h9$2Q<3Q:nQ;[!#[>&Q6E!sq'O6g02eIS<4Q11!vU+O1S<5Q<!#i$$U!y%$?!ss&S<!sX$fS<7Q11Q<6Q<2Q:N!#:0$Q:OO3O4O6O6f0O6Q5~O7g02fBS<8!#f~$:U!#bu2i!#8>%!#bu%<9f<O5!#Dy&WQ:U!#DL':UQ2\g02gkS<:Q<9!#3w$!$I,%g02iQS<;Q1Z!#eG':^!#h2$1S<<Q3~Q:_O1S<=f;!%1<$k@S<>!sV&^!te3j!zH&!te'?!#d\%:dQ<=O1f=Q!#dC/Q:cQ!sJ$!#d>1:eO2S<@O:O!&[s%!#g7$<<g02llS<A!st$O3!u7$nNS<BQ1ZfAQ2>flfmO2S<C!th3k!#[?$!th+D!th&!&^V'2:!sH'S<Ef>!tw6D!tw/<@Q5~O;Q3|!tm&A!v]&<C!#c?&<AQ<EO1O3Q<Cg0307S<F!sl%Q<EO3O4g031[S<GQ2>fmfnO2S<HQ1pQ3q!wy$33FS<IQ1EQ<A!tv0!#G'$!x6$O1f2Q3UO6!xg&1eQ<H!#m:%g033fS<JQ2>fnfoO2S<K!t,+Q!t$8o!t$/S<Lf3!t',e!t'$K!#K2$<L!$QN&!&\h%eQ2>fofpO2S<!#KV$S<N!tR$5QS<!$+{%Q<NQ<NO3O1Q22!&eG$<P!w&$!s1$Qg0370S<R!su&qfrO2S<!#ws$S<T!u,<r!u,1UQ<Sg038YS<!#E8$!#Qc%<!%M2$!&Sq%<XQ22!#Qb$!s-'<PO5S<Yf3f2g03:9S<Z!u/'TQ<T!#HP$!#d`'<TQ<UO2S<[!s4$!$iC$S<\O3S<]Q1NQ7l!s+&7lO2S<^O2S<_O2f1Q<ZQ<]Q<_Q6B!ss,!tr%`Q<`!sv&1eQ3q!s=&aO2S<bQ!#3x%!#{/%f0!sD$pB012tS<c!tu%f1O6Q!#3o%bQ<`Q:NQ!vc$Q3q!#3o$Q<ZQ7lQ<^Q5~!s2&7lQ5~Q5~O4S<dO4S<eO4!z`$:TS<fQ<S!t&$[Q<YO4eO7g03<3S<g!u{%!sE$YO4Q!{2%rfsO2S<h!z'Bs!{,07!{,3h!{,&Q!{$%sftO2S<i!s{Bt!xy1jf8!{$3i!{$&j!{$7tfuO2S<k!w<&lO2Q!z{,lQ<l!z{$<PQ<QQ!zf+vfwO2S<m!s[&n!tk<w!tk1oQ<mQ!z,%Q!z$,nQ<n!z$3nQ<!}v$p!s4$m!#@I$3S<qQ!yg-q!yg1n!t]&rQ<r!s]&!y\%s!y\,<c!t>%!yI/sQ<r!yI$m!yI1!y#$Q<f!so$nQ<p!xz'Q<g!tp%!uE%O4!uC$!u5-2>fwfxO2S<t!tb&uQ<uO3S<v!u]1t!#C[$<wQ<wO3S<xQ!|C%yO2!zn$ZQ<vQ<y!wx&<uO!vV$!sM$!s:'wO2Q<d!#CV$~!{#$=VS<zQ<t!$+V2<uQ<w!$+F&<{Q2lg03?6S<|g03@WQ!#34'!tb%}!#342!&s<$<|O1O3S<~O3S=0eQ=0g03B8S=1Q!&o=7xfyO2S=2!v#%=3Q1eQ=2!$,z/=4fMfMQ=3!yU3y!yU'S=5Q=2Q<YQ<~f1f0fAQ3UO<Q26Q=4fMQ:@fMQ:FQ=3O1Q=5O3O3!wZ6yfzO2S=!#\?%=7Q=7O3S=8!sN0=6!uv%=9Q=9O3S=:!wZ%=;!wZ+=8Q=!#{O$1Q=7!wZ%!sM$!s:'9!wZ1Q<zQ=!&rT3=7Q=9!uy&Q!vm%<eQ=<Q!vh;zf{O2S==!u5&>!t|$=!vh1?f_fOQ=>!vh3{!vh,@Q==!vh&3f0fI!vh,?f_Q:@fO!vh$>O1Q=@O3O3g03C`S=AQ1ZfPfP!$$5+{f|O2S=B!#4f$1S=C!tE3|!tE,DfCO6!&^W&Q:@fPQ=CQ=D!wr$!t'%afQ!t',|f}O2S=E!t'+F!t'3}!t',GfJ!t'+aQ:@fQQ=FQ=G!t'$:@fR!s~,}f~O2S=!#>r%1!s{3~!#4`'3Q1F!x?$Ff0O2S=!#ce$Ff0Q:@fS!sw,~p+01@O2S=J!sz9!sF%!s}+O3Q:p!#`V$p+01EO!#{M,!sY%!s~$!s\$p+01A!$;N%S=KO2S=LQ8PO4S=MQ:tQ:u!si$Q1\!t3&Q1cQ=KQ8PQ2?f]!#y`&!sd$N!#{k1p+01C!#{n,!t:&S=OO1S=P!#{q0!sS+!#{t1=OO2O3S=Q!#{tD!si'3]!sv,!#{zB!sM$!tM-!#|$&!se'2O<Q=PQ2`Q=O!#|'K=OQ=O!}a'O!#|'%cO4Q=QQ3_p+01D!#|-,!s6&!#|10!tN%2S=R!#|41!s7$!vV%!v?&RO2S=SQ=R!#|4,=R!#|4-=S!#|47!tG%2O!&sT2Z!#|16ZO!#|15ZO2S=TfZ!#|1,ZQ!#|12=TQ!#|1;[O!#|1<!#yr,!#xrD!#v8D!#uXD!#txD!#siD!#rup4]O3S=U!#rjM=U!s[$Q3IQ!#rT~!#rT3!#qq$;IQ;JQ!#pl2!~|%V!#SF'=V!%3k$!#pbs!#pU0p+01HO2S=WO2S=Xf3!|z&JO1!sA$!#5Y%G!sN&!#59%G!#pg'`fi!#pgPQ!#pb&p!#6t$O2O6Q!#p`&!s:&!#pc%=M!#pc/p+01F!#pfu!uV+F!tM$!~O$!#pr'p+01Cp+01Bp+01Af6p+01@f5f~!#p~'yfxfwfvfuftfsfrfqfp!#p~%zOOfoQ21fn!#p~<p+01Ip+01J!#7C%LO1O3fm!#q/0m!&tr5p+0!'Q&$!#q/&!s7%2f!x$$J!#q5~!#q5+!#a}6!s+5!%zt&rO2S=Y!#e5$=Z!#e54!w/$!#D#%[!#q?:!sy1lO2S=!&hP%=]!#d}'|O2S=^!tT9!t,$_!sY&`!#d~3!{W$A!tY$O2S=a!}Q&bO2S=c!#e1-;]!sj&dO4S=e!tJ+~O2S=f!tJ1!&o`&yO2S=g!t`3jO2S=h!st&iO4S=jQ!&oX:nO2S=k!sR&l!u44@!~3&!u2$m!#g7;!#AL-BO1O2S=n!#gIH!tT%zO2S=o!tj3kO2S=p!tj&q!v/+{O2S=r!uE9oO2S=s!sY&t!s;&wO2S=u!u&:;!u&-v!u&-S=w!se&}O2S=x!u57!tD'qO2S=y!tD&z!s;&xO2S={!sQ,;x!sG&|O4S=}Q!&ok:mO2S=~!sR%>!$DB$=fvO2S>1!u99!#i^$W!#tu@>2fgQ;mffQ23f2!#tuP!#t~1!#tu45Q52O1S>3O1S>4!#rm%1S>5!s1'!s$;S>6!#tx%>6O2O3S>7Q;ig03EG!#tP%!#tk-!sv$!&|G/!t@%8!sI&>8!sj%9!$W8&W!$V{%1W!s?%:O4S>;!#u/%!v0$!{P&!&1},!#u#/><!vO$Q:@f2!#J;%=aQ2\!%g,$>=O2S>>O1g03F3Q=vO1O3S>?!#uS,>@!#uS/>7O2S>A!#uS1;mO2Q>A!#uS2>7!#uS@!u@$O4O2S>B!#uS-!s^$>BO3dQ!#uN02!#oR%=c!$I]+>:O3S>CO3S>DQ8PQ:AQ8P!#m^%=v!y^$>?!#ul%!#u\,Q!#uWM!{#$sO2S>!$%h%>FQ!#3n1!#7R$CQ1pO2!#7O9>0O4Q!}=+!|t'!#6g2Bp!#I;%>!$O_%>H!sl$=|O!#us'p!#OA%>I!ty1DQ=oQ!#3n$!#6'&!#3I&!#5h5!t3$J!#5hGC!yb%K!#5hH=rQ=]O4Q!#9f'=`Q!#3N-!#4l4!t-&L!#v9-!#9$1=ZQ=gQ=i!#v9-=lQ!#5l:!#3Y$X!#v9@h!#|5&mQ;zO3S>Mfg!#v-:>!w7$Ng03GPQ1Zf2!|V$!#oC/p!#Rz&B!t?%!sE,=nO1Q44O3O3S>O!z^$3Q>DQ=vfCQ2!$Vy33O2S>PO2S>Q!#q@%8PO2g03I?!s\$bQ>>!#v:%>D!xH,=b!$:y$>RO2S>SQ=c!sK6!|#&cO2!%8u%Q>SQ:n!|a$A!|[$Q6E!sq'O6!#c&&=Q<5Q>R!#3F%1eQ2?!sf&S>T!#c9%>TQ>RQ:N!v8$!sE$!#vM%S>Ug03Jk!s?&8PQ=NO4O5O<Q;}Q>NO1O;Q;~!#Fo%FO1!~6$DQ=vQ!#yg$>2fgQ>Mff!#yg%Q<1!sP$!sK$cQ8PQ>U!#wZ'Q!#wU$!wg$>OfC!#w7-=a!#Jo+aQ2\Q<:Q>!+,A$!#w2&Q!#w,$3Q:FQ>HO1S>VQ42Q>LO1S>WfEQ5~Q!#vx$3Q>G!xq6A!{8+!xq/>K!xq-X!xq&:dQ>WO1fDQ>QQ1!#u=/!sJ$O2Q>P!#w6,dQ43!|9%Y!#w;03Q>VQ<A!st$O3O2Q!#w1$4!#3[%Cp!#Td$S>Z!u#6Bp!#VK&O!'Ve3!~^%!sC'!u6'[!u6&42!}}0!sM&S>\fE!uH6[!uH/>Y!#w_14!#:=%>ZQ>=!#]F&>\O1O3Q>ZQ<F!sg%Q>\O3!#oI&!tC$p+01EO2S>]Q1pQ2?!#le/!tp2E!v\%^!x`%!#w\5>]!#6t%_!#oX&p!#Ls&FO2S>`!t2EF!#3u%!v&&a!#wc3>`!#R%$>a!#oa5p!#N7&G!#_G&>b!#od->bQ>b!#od5p+01Hp+01IO2S>c!sa&d!tw?!+'F$>e!tz,fQ>cQ<VQ<XQ!#k/4!#w=$>g!#p60>dQ>d!#p61>dQ>fO2S>h!s4$c!#g3$3S>i!#p6,!s3$!#p6+>d!u%&jQ>j!s]'e!w1$!s=$kO2S>l!#vw42?!#vw'>m!t\%!#pT,>lQ>jQ:NQ!v0$Q2?!#pT3>c!s[$hQ>g!#pT'!u6$!s@$g!z$/!#QM$O2S>n!xtEJ!xt/!#vT3>n!#sB$!yz-Jp+01KO2S>o!t+EK!yz1p!#v]3>o!yz&p!yz:Kp+01L!yz+q!yz0qQ>q!yz:Mp+01NO2S>r!sa&s!tw?N!tw1tQ>rQ!yY4sQ>s!yY3sQ>tO2S>u!s4$r!yY+v!yY/v!yY1s!t`&wQ>w!s]&!yN%x!yN,>m!t>%!y;/xQ>w!y;$r!y;;r!s[$u!y;0sQ!uE'!#vi6!us$p+01OO2S>y!#p+$>zQ>zO3S>{!uc1y!#U:$>|Q>|O3S>}!#r;$>~!#r;'>{Q>~!x2&>z!#r;$!sM$!s:'|!#r;4>y!#qh2>zQ>|!#r;/?0eQ?0!#r;:!u6$p+01PO2S?!$hc%1eQ?1!#r>/?2fcf@!s?&!wI$?3!xz6P!xz'S?4Q?1Q>g!#v6&E!#rL'?2fc!$s='?3O1Q?4!#v68!sx$p+01QO2S?5!w#%?6Q?6O3S?7!sT0?5!w#%?8Q?8O3S?9!w#%?:!w#+?7Q?:!vk&?6!w#%!sM$!s:'8!w#5?5!vT3?6Q?8!w#1;eQ?;!w#?Qp+01RO2S?<!w#,<!w#1=fufB!s?&!w#%>!w#6R!w#,?Q?<!w#&3!w#1=fuQ:@fB!w#$>O1Q??!#uC,ffC!#sJ'!sy$p+01S!#3,%O1S?@!tF6S!tF,AfE!#uI'fQ:@fCQ?@Q?A!t1-wfD!t10Sp+01T!t1-B!t16T!t1,C!t1-wQ:@fDQ?BQ?C!#vT&E!t+0Tp+01U!t++!t%6U!#4Q'3Q1FQ!#vP0F!ss0Up+01V!ss?V!ss,!#e~-[!#e~y\!t'$p+0!t5%Y!#e~/Xp+01W!td$!#e~$Uf5!v1$!#f%&p!~='Np!#8$&Lp!#8j&Jp!#;9&Hp!#g8'!#fG$p!~'$!s`$EQ2!s5$D!#fP@^p+01_!#fP%aO1O3p+01C!#fS/!s81!#fV0`!#fV2`!tV'_!#fV~!#fVYp!#m3%57O4S?D!#V&8W!#V&>!sv5BO2S?!#V}%?FO4S?G!sC,RO2S?H!tZ<FO2S?!'U'%?J!#Vv8!vt$WO2S?K!#3h%LO2S?M!#Uo-=!#a7%?N!#W20TO2S?O!tM1D!sE,OO2S?P!sm,>!tY'Q!#WP-!u,5DO2S?!'T{%?S!#Wn;WO2!#WkG!+/I$!#dN,?T!#fUBp!#;A&U!tm6AO2S?!'Ua%?W!v-/QO2S?X!uN<EO2S?!#ld%?Z!s>,MO2S?[!u9:;!u97!sb,SO2S?\!uA7!tG-!&ox&S?]!s;,NO2S?!'V\,=f!sJ&_!#Ya-!ss5CO2S?`!sR&a!s>,!yM$b!u<9!#Z4$l!#Z4=S?cO4f|Q><f{Q23f1!&qZM!#fO0!s>83i!#9:$!'3%%S?!$\f,!s9'!$\l3S?!$\\&?!$\\$?h!'E,/!#f`-?!$\M0!sA0e!sA,4AQ3j!#fZ%3j!s{%iO4S?j!'E@;?GQ!~A+!}{5?K!#g&,5Q!'G\$!u3%kO2O2S?lO2Q!}o&?OQ!{b'!w5&!sn&!sh-!+gn,?mO2S?n!wW2!&rn1?hO2S?!$]l2><O2Q?!$]l3?!$]lA?!'3T'?!$]l/!s^$?p!&rndp!#S/$!z|&q!vl3!#7H$X!#7H>?aO4Q!}$+?]Q5|Q?_!}K1UO2S?!#rF1DQ?UQ!#35$!x<+!#xH3!#52'X!#52%S?sO2S?t!#58@X!|]4!#55;?XQ?FO4!yi0?^!t':;!t'7Q!#8@1?DQ?PQ!#7z$!#3<&?SQ!#5#:!~i%m!#ew@}Q?nf|!#rO/!'3L3?M!#lz+?iO3O3S?uQ?l!#d&%?u!|3-L!$}\$?vO2S?w!sK9!#dO$?MO2!$x,%Q?wQ6D!t6$A!t0$Q6E!sq'!#dO1?v!}B'eQ2?!sf&S?x!#Pw%?xQ?vQ:NQ?K!sE&!#dO%!&tt%3LPS?y!su,<5!zK$!+<d%p!#E5$Q3gO2S?z!y;$ep!#?0$!vc'S?{!u+'2?!#Ji$1eQ!sS$!sP%!uI'k!#Uh+=!#Ad$Q<5O2S?|!#Ke%!&-K2!%_N-!$2pD!$~b%!%%{'!$3b&8vO3S?}Q!%%~%?~!$3?%H!s^:{!sP'@0!%#D%?kO2!&Kb'!$3_F!uF&!#Or'!$}\$0!ve%@!+<r$ef!&Rb-@!xh'S@3!ve/!sS$f1!sC+4!t[&!$35-f0!#3@%\!#=F'!$2+$O8!tQ$!#BV4Q?{!#Jo&2Q?lO3S@5eQ@5!%\0/!sU+W!xb&!#o@,S@6!sg,1!%\P%p+01]!#K;y^!t'$p!#KE'!#K;/!#KN$!tq$!#K;$W!#K;$V!#K;-Qp!#Tk&!#KEF!#K;+R!#K;$G!#K;%F!#K;@`p+01a!#K;%c!#K;&E!#K;3E!#K;9b!#K;2b!tV'!+Xa~!+Xa1!#7d5!s+5!#:t,J!#:t&@7!#:t8Y!#:t1S@8O2S@9!#:z-S!#8,-?DQ5|Q?Q!#:z0VO2S@:!tU1D!#9M'5!#@8<!#:z'Y!#I-'S@;!#:w@Y!#:wMH!#=14!#KC-!#:w4!t'3Q!#=I1?q!#=I+!#:w'Z!#;t;!#:w$n!#:w@~Q?nf}Q23f3!%]c5!#8R1!vP$Q@6O2S@<Q?sQ!#7K$!+:i>!#7H?!&[R$B!%6v+8vO3S@=!&[`43B!&UO$@>Q3B!#6tI!#6k+!u-%3\O!&R>&!+fQ%@?!'nR%!#67$!#61$YO1!#6#7@<O2Q?t!%jp2!t%$!#5a$Y!{2/@!#5\3^!#5\y_p!#5a0!#5\/!#Z1,!#5\$X!#5\$W!#5\-Rp!#5aN!#5\+S!#5\$H!#5\%G!#5\@ap+01b!#5\%d!#5\&F!#5\3F!#5\9c!#5\2c!tV'b!#5\~!#5\`!+00'@A!#5\8Z!#IR3S@B!#5Y-Z!~g/!#J@4!#<|$Y!zA&!$Q6,S@CO!%lP,?W!#650WO2S@D!u-1D!#4c'!#65+]Q5|!#4c9:!t@$!#5hM\!#7w4?!%2/9!#5h$!t'3Q!#871@7!#87+!#5h'J!#6e;!#5h$o!#5h?p+01@Q?nf~Q23f4!#5kD1IQ@@!#lD$@EQ@8!#5ka!%MC$@=!%EZ&!s~$FO3S@G!#5k+!%Mh%DQ!s@%HQ8v!#5kS1IQ3\!z;&eQ1If0!t;&!'1d,!#5p0Z!#5p:EO2Q@9!#5p11IQ@!$9=$!#5^1_!#5^y`p!#5c0!#5^/!#hn,!#5^$Y!#5^$X!#5^-Sp!#5cN!#5^+T!#5^$I!#5^%H!#5^@bp+01c!#5^%e!#5^&G!#5^3G!#5^9d!#5^2d!tV'c!%B8~!%B8,@J!#5aM?b!#5W%K!'vg-?J!~+/!#DQ4!#5,$Z!#5,%!$PA,S@L!#5,/FO4S@M!#50-XO2S@N!tU1D!#4''!#50+!#j,0!#@j%LO!#f=C[!#3<1S@O!#5K>O!#7i4?!+48;!t-7Q!#7M1@A!#7M+!#5K']!#6H;!#5K$p!#5K=S@P!#5N$AQ?!|X$@Q23f5!#5Q5!zE'Q@L!zC+S@Qg03LmS@R!#yP;!}/$\O2S@!%&Z%@TQ1eQ@!%{R$S@U!#yV&@Vfof6!s\'f!x^$W!$885Z!{B$!%0L'@Xfk!,<T$f;f8!$`22!&7q;x!%`E5!&f@71Q11f3O2S@YO4S@Z!+ZIv8wQ3I!&76+Q3M!&dnE!%`j9Q!%XGG>Q@F!$d[$@0!$d['g03N_!sb7O5!+s>I!$dp-!$dd:!$@U$e!&dS-S@!x^$f!$jk%2gf5!$2d+1ef!#\^%@\Q2@f3!#\-&!#:^&!s=%!#X~$S@]!}|&7lO2!$dx?!&7s0!#]y0\O!tA'^Q@]!t:-1eQ@^!#]_%]!tW'3!%,2$3X!s<$f2!sk,f1!&8c&!uN%!t9&@WQ2\Q2vQ9lO1O1S@_O2Q@TO2!|n$UQ@W!u9+eg03OCS@`Q@V!s^&<:Q@XO1O1O3eO9!#8W%[f6!#8W$!|,$Q1!+oT$S@aei3?2HjpB013!,&&$!wS$@QQ@a!#8n-!#~f+_Q@J!#5#6!#46-K!#7[0IQ@L!#>-%S@b!#FA-!#8:%@MO4Q@NQ!#6-&@PO4S@c!#4$<!$Xb?!s5D!#q?1rO1S@dO1S@!%Na-@!%NaD@!#q'&@!#q'$@hg03PlS@ig03QXS@!+V@'!+6y,@!#q501J!+8S$@k!sI-!#q=,14!+AX$@lQ?!sI$!s/$!t=%mO4S@n!#qE%!vM'3SQ1=g03RJS@!#Bc$bQ1qO3S@pQ21Q2F!%yW,000S@q!#8#6!#pG/@hO2S@rO!#pG0?nO2Q@r!#pG2@!#pGA!u#$O4O2S@sO!#pG,!s^$@sO3dg03S7S@t!yg$!#pIQ?[!#?:%u!zA3!#>n$\!#3]-v!zS+w!zS/]!#<H-!#N\4!#9y%Q@v!#?U/aO!#M\/YO2S@!%N[3!#>2&!#?R+q!#?R6v!#?RD\!#MtMr!#B34!$&i+!#?O6!t'3Q!#Al1@K!#Al+!#?O'D!#@L;!#?O$q!#MtCB!#Jl$AQ23f6!#p\3W!{A%Q@p!$Wz%?nQ4kQ@l!{K$m!$5r$!s?';zO3!&&$/1Q@qg03T^S@yQ@pQ?mQ20Q2EQ3qQ@lQ@m!#n&%20!#n5'2EO2O9O4Q5~Q@pQ3SQ2^Q3S!#[g$z!{X&!|r&w!|r$f0O3!&3p%!sA+!z?2^!u|,!#Lq'!s`'!#Lw'c!#Lwyd!t'$p!#K1&a!#Lw/!#M<,!#Lw$]!#Lw$\!#Lw-!$6j$p!$8w&Tp!#M3?!#Lw+X!#Lw$M!#Lw%L!#Lw@fp+01g!#Lw%i!#Lw&K!#Lw3K!#Lw9h!#EZ,{!#;I%h!tY'g!#[Z~!#[ZW?U!#4c%|!#4c8_!#4c-}!#4c'~!#4c,@7!#4'-ZO2SA0!t54!&Ip%A1!#5%8^Q@}!#5%/J!#5%0\O2SA2!s|1DQ@DQ?D!#5%-!#><1!#5%%}!#5%D_!#5%L@NQ?qO4Q!#6`'@u!#j2,!#5%6!t'3!uM,[O2SA3!w`:!'vN%A4Q@:!#8h$!#5G'@A!$#F,!#5G6t!#5GCE!#5%$f1!#=06p!$?Z&!+IP-4i3@2KXpB113@f1!#3p>]!#3p8SA5Q3TO3!#|J&pO2SA!&V_&1p!,-=&qO2SA7O3SA8dSA9QA8!'%8%A7!sO$!+d/$3VISA:!,-q-!tN,`!tN2SA;!zv$A!&F%$A=!tU$!|;$pf1Q1pf0!&9g$3SQ!sz+!{K$!sd%>!u,%!&G>$A<!tT+QA:!#]8&A?!sz/0Q74QA;!&{L$A@Q7?QA;O1SAA!t6/A!#`1%AB!t-%!#KN+!t''1!t~%C!sF&GQ11f2f1O3SAD!#3>$SAE!s>&1f0O3SAF!sd,2f1O2SAG!sd$SAH!$$Y%AH!sX&3f2O3SAI!s>%g03Vf!#Qg%1n20!y$'1!y%$00!%;Z$9i3A1npB013ASAJ!u&&AEpB1129!y3$ASAK!ux%!wW+b!wW2!&fn$ALQ1p!uD%M!xt&!s9$O3SANQ7p!sf,c!#45,AO!vT&P!&\h%OQ1WQAPO!'-=1!sb'e!x{4Q!tM&RO!',B1w!s\,d!t@/S!u',!'$I+AQQ1!'$?,!s|&O2QARO!'$7/!s@&!'$73!t9'f!t9/!,zf$SAU!tr&VO2Q2hQA!+7c$O!'$J,!sI&!'$J3!s}'g!s}/!$G6$SAX!s}&Y!vW%A!,3f$!s},4Q!sI&!'$]0!sz'h!sz/!#m<$SA[!wN&!'$p/!s<'!'$p/!sm'i!sm/!#fn$SA]!sW%A]!'%'1!s?&SA^eQA^Q!#Y85!&:S$JQ;0!'#j-8f!&j6+8LO3SA_O3SA`!#Ye,z!'A_,Aa!x'$!#Yj'SAb!#Ym'!#YSE!s=9!&y-J!#jf-!'[U'8u!'V&%SAc!#XY&!&8\`!&6X$@F!#Zm&!&jWY!t1@vQ!,7C/Ad!,OW$Ae!v$I!&lp$!&6X'O8SAf!%@tP!y8,!&v4+IQ@!#Xy+!'Pp$3!,cc$SA!'03+!#6^%Q1p!#Ca$1!&38+!sP$hQ3X!#PF$!&1^$S!s`'SA!+#y/!#Zv4f0!|U0k!{f/j!{f&k!{f%74Q!s1&SAl!sS$f6f8p+01M!#ZQ+GQ11p+01j!tS$ep!&t9=2s!s+$ei3B!'KE$!&k7$B!sk,c!sk$g03WFSAm!s>$0!#4F$2IO3SAn!vd&!%BJ$fO!,`&$!%N{A!sg&!sY+!%ND-f!uo%o!,yY$Q2_O<!%Ps2f!%Ps1dO2SApO1SAqO!%Ps3!,E-6A!$iH$Ar!%PsH!,E1'!tn'!%PsE!uU/AoO<QAqQ2`QApO!%PdJApQA!+Hy$1!u#%<O<p+01GO4SAsQAr!%Pj%g!%Pj1g!v_%t!%Pm2fO2SAuO2SAv!%Pp/AuO!%Pp0!sK%wQAu!%Pp,Au!%Pp-Aw!%Pp'SAx!%Ps2gO2SAyO2SAzQ!'DF$!#8?%SA{!#=$&[!#=$:j!{e/|!{e&}!se&~!#='0SB0Q7w!#8S'B1!#<o,}!#<o0}!#<o'~!#<o+SB2Q7|!sC'SB3!#<u/Al!#<M%l!#<M/SB4Q80!}>+B5!#<S;!$St,SB!%a<%B7!s]&8!#<S$B8!#<S/SB9Q84Q!sL+:!#<Y8!$I3,SB;!t$&<!#<Y2SB=Q86Q!s?&SB>!#<_8!$6/,SB?!ss&@!ss%B@!ss,A!#<b%!sB&SBBeSBCQBB!&R1G9o!&QW+!#<i';0O!';B+!s;%QQA_O3Q!#<`2!&Pf7!'v#$!'Vl'BDf1Q8kO4!#=#~!$$['?}!#nL%!#=24~O3Q8u!'l6,!#<;C!&QiO!&QNCG!&Q;0{O3SB!-#9aBE!&Q;/!&Q8%!uNC4\!#?y_@=Q!-#3O!#?b?u!#@m~!#@m,!',w+BF!#BPD!&P7-BG!'m3J!#A?%!&Ui'BH!'8zi!%[;?!#Ai/[!#3/%I!#Al+5!#uc$!#Ai'!&OA$6Q!&O&&;Gf7!~4$3v!#=<'f3!#4+-Jf6O3SBK!sE%f6!#OV$BLQ;L!s9,!#56'!s+D!&MuR8!t'$SBM!%\F1!-L[%BN!#7'-2!,rm-B!#Q-%B!#Q-$SBQf8Q74Q!s6+R!sX%2\p+022O1f6f9f:f;f=p+01RO=!#CD-!sM&1!#B+%!#CI$!'8b?2!sJ%!'8h$;!#Ca,!%]D&4QAnQ4<Q!->n%!xJ%!,w|~1M!,wm4p+02M!,wp2!#h+&2OQ2=Q!-LOV!#V]+2:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$!#WS$!-M/$G!s+$H!s+$I!s+$J!s+$K!s+$!-J,$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$!&m',!xN$HQAy!${G$!#k+&l!#k+ym!t'$p+01k!#BG%!#k+,ip+0!wg$1g!#k+$f!#k+$e!#k+-!$9g2p!${N5p!${E'!#k++a!#k+$V!#k+%U!#k+@o!|9&vf:!#k%&T!#k%3T!#k%821!$8z121!tS&20!#j~~!#j~W@!$w{%B!$v`0A[O2SBT!#jd,!#fv+!%aU%BU!#gP-cO2SBV!t+4D!sR&W!#ju8gQAZ!#ju'SBXO2QA!#hQ1eO2SBY!t#1!$yT,`O2SBZ!tl-!&R+%B[O!$yT6?r!sE&\!#kO5AZ!tU%]!#kR@h!#6l$^!#kUH!tx+aO2SB_!tY-H!tY&`!ue/bO2SBa!vf4:!sR&b!sP,^O2SBc!tw:;!tw-d!#lI7dO2SBe!u&77Q@!&N2%Bf!sV,_O2SBgQ@|O!$xf6?O!sX&h!sX,]O2SBi!to9!#lt$!&tW+2!ty%j!#lw5N!}h&MQ23fB!}h,SBkO!-Y|$mi3C2IHpB113!-3c$!-XU~!-XU$!-XB6p+02L!#9Q;N!#6Qh25!#4W'f[f\!-=6$!-e<$!-d7$!#3Aa!#;C~!#;C~!#;CUQ2I!#;D%uO1O3g03X1!#8%%k!#;Fy!#;A,p!#h6$!#;F,!#;A$p+01f!#;F$e!#;F$d!#;F-!#;AKp+01V!#;F+`!#;F$U!|\&T!#;F@!t{$o!vB'!#;G$S!#;G3S!#;G90!#;G20!tT'o!#;G6SBl!#;J~!#;J:!#54&!#;9&XO2SBm!#;9,B`O4Q!#73'Bb!#:b8fQAW!#:b,nO2QA1O4O4Q!#6]2DQ!#6?'!#:7&!#6-&!#9~0!%^X$Bo!#9~@!#_K$Bp!#9~HBZQB[O4Q!#9y'B\Q!#7D:!#95$!t-&q!#95-!#=y1BWQBcQA4!#8b-BUQA!u-:!#8D$|!#8D2r!#8D5!$/4/A!#8D-sg03YWSBtQ1!}Sf!#AaMBg!y0&!uH-B!$h@$!yH+S!#<Q-iO2SBu!sm4i!#;q%v!yf9mQB?!$,A-B\!#=O0kO!$,>3!sB+fO2SBwQBW!#A37A3!tH&x!z36B!&d6'!x$7!z0%!&Vq$!#A,PgO2SByQBf!u:/hO2SBz!tn4!t$%SB{!|I-!zX7!tV3!t#,jO2SB|!x-:c!t,&}QBYQBb!#@W7A0!sK&~!{R-!{+6p!&-V$!{//!{+6T!{+&SQ23fH!$D1,!#8_'!#8Z,!v7$!#8_/!#8Z$p+01e!#8_$d!#8_$c!#8_-!#8ZKp+01U!#8_+_!#8_$!tq0!#8_,SC0!#8b1mp+01n!#8b0R!#8b3R!$9-9o!$_#2o!tW'!,287SC1!#8blQBnQ!#36S!#3,QB}!~w1<!~w1fO4Q!{X+B{!~Y9lQB;!#9A+C!~\$h!#6v$!{:2D!{%,!#9A'~!~47;!~4Em!~4M!#3b&By!tC'x!|5<!}a%!t'3Q!#5g1BvQBeQB\!#98/S!#<d+!}2;C!}2DS!{?&RQ23fG!}27!},-p!$,f$!}2-!},%p+01dQC2p!}+$!}3$b!}3/!}-Lp+01T!}3,^!}3%!tr0!#Bl<lp+01m!}01Q!}04Q!}0:n!}03n!tT'!,V2GSC3!}0UQBo!}$L!|wS!#;~0B7!|w1!z]3!|w8kQB!%5L+SC4O2QBU!z]75D!z],!|w+!,vE5!sv$O2SC5!|zAl!|zN!~?&B!,<D&B~!{}<!|z%!&xN3!#<Q1B{QBVQBh!|z0fQ!#W;-!|z8B!|zDR!{-&QQ23fF!|z7!|u-p+01f!|z0!|u%p+01cQC!sw$bQC!|{$a!|{/!|vLp+01S!|{,]!|{%!ts0!|{=kp+01l!|{1P!|{4P!|{:m!|{3m!tT'!-:-7SC!|~67!|~MQBm!|vC!|mS!#::0AkO2SC8!|p/!zS3!|p8jQAj!|p-9O2QB`!zS75D!zS,!|p+f!|p6A!%An$C:!|pAk!|pN!~8&!#b='BS!{s<!|p%!'5u3!#3p'!sg&xQBaQ!#dH$!|p+WQ!#c#-!|p8A!|pDQ!z{&PQ23fE!|p7!|k-p!$DD$!|p-!$WD,QC9p+01aQC!vN$`QC8!|q,!|lLp+01R!|q,\!|q%!tt0!|q=jp+01k!|q1O!|q4O!|q:l!|q3l!tT'k!|q9;!|q5!#^hEQBq!|i:!|`S!#9{0A}O2SC=!|`/!zC3!|`8iQA|!|`->O2QB[!zC75D!zC,!|`+W!|`7!+/l$C?!|`Aj!|`N!~$&!#N}'Bf!{c<!|`%!'sk$C@!|c0w!v^1~QB_!#Z'$!|c,bQBg!s~9!|c+@!|cDP!zm&OQ23fD!|c7!|^-p!$MK$!|c-!$`|-C!wj$`QC?p+01_QC=!|c,!|^Lp!|Q$C@!{6'[!|d%!tu0!|d=ip+01j!|d1N!|d4N!|d:k!$`f+CA!|g&k!tW'jf!#tf_QBp!|Y1!|PS!#9[0A]O2SC!%<^-!z34!|P8hQA\!|P-CO2Q@|!z075D!z0,!|P+b!|P7\!sq%D!|PA!'n}$CE!|SJ!}s&!#Mo'BW!{S<!|S%!t-&F!|S0!#v20BS!#a8'!|S,\Q!#sG:!#`8$~!|PDO!zY&NQ23fC!|P7!|K-p!$HZ$!|P-!|K%p!|H%Cp!|H%Dp+01^QCB!|P,!|KLp!|=$CFQCE!zx%Z!|Q%!tv0!|Q=hp+01i!|Q1M!|Q4M!|Q:j!#:72j!|N'i!|NYQBr!|F$!|=1Bk!v|,!vw-p!$\u$!v|-!vw%p!vt$B!v\$^QB]p+01]QBT!v|,!vwLp!vh$BdQB^QBjp+01Y!v}%!#wJ/!v}=gp!}<$!v}0L!v}4L!v}:i!v}3i!v}'h!v}QfA!&8L&kQBsQ!$qySQB!sU$]QBop+01\QBm!$q|ZQBqQBpQBrp!$r#9!#iq,O3SCG!vn0!$r&'!vn-KfAO3SCH!vq0!s;&I!vk$YQ1ZfAO2SCJQ11Q!$q|,C!vm%!$q|CSCKO2SCLO2SCM!$wz%kQBsO2QCGeQ<ZQCHQCMfD!s1$IQCLfB!s1$JQCKfS!tD'!$H1,!$]I+x!s/'{!+HO8!+HIN!$A6V{Q!/&W3!$]%e!$AW'!sr+9w!$@uJ!vG&!{n$!$jO%CN!{n&G!$Zo%SO!$j\+3!$?B3!%h-1jf2f1f6O4!$=F-!#4W%O3!$nJ$!sN$Q11Q!#>K,F!#>K@!%4T,!#5h'!s'$O2!s5'Q!/o5$fV!#5w'Ep!#Sy&i!s0$!t$$!s0+!#N3'6epB013?f2f0f1O7i3D1JpB213Dp!%5v,!#:;+!s$0!,21$m!sP$C!{H%!$[G$p+01HO8i3E2!/;R$3Ei3F3I!+Qy%F!s+$@!$?q+!s2%!s8,013@Q!$nM%5Q5eO3Q!$r-9QA=!sF$!tX$!$qJ4>!sc%!$q75?!s]/0QA@Q!$pr-B!s^%!y8,!s=%C!s=%7xQAD!/t}'CO!s7$FO!t&+G!sM$SCP!sH%QCP!sH$I!sY'g03Z1!$p@CW!s+$XSCQ!tV&C!$&e$W!s+$XSCRQAM!t#$NO1g03ZR!#4D%g!$&Cy!#RhJ!#pb$a!#fU$`!#\X-!#Re{SCS!#7h/jQA!|2$m!/GK-!/G?3QB6!#;B+!#R,4O!$%c]SC!/@w$8!wRi!uU3p!#U?%!uZ%!#UA/C!$3tf!#JYD!$&?0APO!#gT-A1O4!#G&+B!&yt9bQAO!#}$-@7!#H0$Z!t>1DQA3Q@K!#JS-!%,L1!#JS%OO!#qJC!/{V$CU!#JPHA2Q@uO4!$'V+B[!%'E+!#JP7!t-&V!#JP/g!vX1UQA0Q@A!#JP-A!%9e-!#JP6x!$'b1CW!#JS5IQ2Fp!%Yi&!/LZ,p+01dQA!|Q$!#J8,p!$4dIQCVQCUQC!}_$!#BVAp!%y%@=!/H&/Q!$mK0!$k}&QASO2SCXO1SCY!#<n&!$m$-XQ1WQCXO2SCZ!$mfSAoQCYQCZ!$k0ICXQC!-Mx$1!tA$O<O<Q!$k%2!$jo0QATO2SC[O!'<\0!s7$1!$jj,C[O2SC\QC[!$jj,C[!$jj-C\Q!'<\6!$48%!sq$!$l70hO2SC]!tH3]!tH3]O2SC^QC]!tH/]!tH0^Q!'=~:i!tJ&!,Hj;!,>c2!$|>'J!#Ec,!+x~%SC_!#E_%!#F-1!+xP'fO3SC`!$g>+!sF&y!+yi,!sf68IQ!+:c$!sB7^QC_O!+hPA!+9Z/!$gm$f2Q8iO4f1Q@Y!$goE!+8yP!%WLByQ3HQ!+8=E;7Q;!+hlH!tnP8p!#H]G!$g~'wO3SCa!$g~`Ca!$g~0!tOG!$c}'Cb!$hS~!$hS/8y!$g_`92Q;@!#L13!$f-]!,SW/!s+$!,SO<!$e_$4!~U%f3Q;E!~r';Gf5!~^%!sI$!+5d%f2!#42%BJO2SCc!#3H-c!#3H,f!$st$SCd!sj$3vQBKQ1Nf;Q;K!sJ+5f6!$f/E!$f%<!,Q2:!#;t&p!$=-%!$f1,!#uF%Q3Z!'Cg2kO2O!#oW'!'Ch&mO1f2!'CL$p+01M!$ec&i3G2z!$eG$G!s+$4i3H2z!$e_$Hp!$eY'!$e;+!s-$e!#;G1!#9?4AvQAxQ!${d$A{QB0QB1QB2QB3QB4QB5QB9QB:QB=QB>QBAQ!$vdMk!$vm<fQ8IO3SC!,o:&!+w_+!#63'Q!#7%,zO!,0Z>!t-/A`!sv:!t\+8Q!sv5!,o5B2f5!#71&!s8%@Yf5Q8jO4O!$x/[!,n/C8o!$vYD@Q!,o%'!,jW]!%7d_!+HB%PO2!,l8%O!$y`~!$y`<!#:P$!/yeFJ!$y$I!wDA!,M@$~O!$x^f!vp%~!+K%'!#80K!,lkV!$}%$!$yt'!,lk-!t39!%:q-!$z%[@=!#<EG@=!$y~/!'UV-!$yE~!%0:$3v!,UR$!%01/Cf!$yc+!$yX-6!$yX7!#:T&5!#:w08!#FB$OQ1Wf5!#Fs'1e!,3v-f7O3QBL!,f]+!'W3&!sI'Q1e!,e`-SCg!sz%Cg!#_v%!#:xC!#;+H!$z/2BMQBNQBQf8!$y&+Q!$y<%f5!$y42!,3Z'!u12p+01!&1t,SCh!u4&h!u4&!$y,$!,3;:!%=z,!,3/%!#;<5!#;:$f8fOp!'Us'p+01@f~OUQ1kQCT!#]?k8!$:sT!#=j$bf!$:q~!$:q/SCiO3SCj!#Zk/kQB!tV$nO3f!&=W0f!&=T6QB;!#]K,!#qE5SCk!#[FZ!wSl9!$IDT!wS%!$IC~!$ICIp+01o!$IE0!$H9V!vr'O2f0!vpf:Q!$UO4QB?!~S$O3fH!yO1H!yO7C!%gJ+Q!$Tuh!uKc;Q!$kHT!uq$!$kH~!$kHAQCh!%0O$3fI!w;1I!}d8O!w;,!$jnf!w9U!wB:=!wB,!s'$!%+1,!wB0!}v-!}Y%g!wB%f!wB/!#b0P!wB,b!wB%W!wB&V!wB@20!w?$!}Y%23!}Y'U!$$x3U!$$x822!$of22!tV&21!#vz6SC!$ofo!~eQ!wse9p!ws~!wsF!%:i%!%S%,!w}%3f!%u+0!s5%SCm!|I3!sf%!&5+-C!$Y&,!wca!wNZ>!wN,op!wS1!wN0!#4w,f!%,s$!|J'!wN-!#kRP!wN,c!wN%X!wN&W!wNA1QCnp+024O3f!$230f!$206!w<&!%Aq,!|C3!tV'22!$6<X!w[;!#5#T!wk:A!wk+2!z1$!t{$0p!#Fn$!wk-!x'-!wd%k!|;%j!wk/!$7p2p!wz@!wk,f!wk%[!wk&Z!wkA4p+025!#50%7!#50&Y!#503Y!#5096!wk36!wk'5!#508o!#50~!#507!wj1@!wj,!we-p!%V1$!wj-!#5?,f<p!wc$8p!|e$!wj-!weLp+01[!wj,e!wj%Z!wj&Y!wjA3!|%&4!#5#06O3f!$IE0fN!|f=!+sO,SCp!w|35!w|'4!|ik!|H~!|H&!${C$!#9d$jf5!|H~!|H9QCp!|C%3f!$WR0!s5%SCq!wP96!#586!{~W!#4fkE!wD,6!x|$p!~x'3!wD/!wa/!#4f$o!#4f$n!{z/!#Rb2p!wX@!wD,j!wD%_!wD&^!wDA8p+029!#4f%;!#4f&]!#4f3]!#4f9:!{h3:!{h'9!#9Sp!#4cP!w^1C!w^,!wT%!wK,!w^0!#4r,f?p+01mf!$ln$f7!w^,!wTGp!|-+!w^,h!w^%]!w^&\!w^A6!{K&7!#4Z09!/KR-!/KF3!sZ&8!#4Q-r!wg38!wg'7!wgc!wBHD!wB,5!wG2!wB0!#4X,f@p!wI$<p!wI$!$dt,!{uLp+01_f4!wB'i!wB%^!wB&]!wBA7QCrp+02:!/5o-!/5c3!w3&9!#BF<9!w0'8!w0a!#4NkI!wR,:!to$p!~`'7!wR0!#4k,f!s2$3f!s4$2!#4N-!%V02p!#4b?!{n,n!wR%c!wR&b!wRA<p+02=!#4N%?!#4N&a!#4N3a!#4N9>!w[3>!w['=!#B68s!#4Q~!wX4F!wX,7!w@2!wX0!#4`,fBp+020f>p!|:$:!wX,!wIBp!|61f!#E8&1k!wX%`!wX&_!wXA9!{_&:!#4H0<!,g]-!,gQ3!sZ&!0D{,SCt!wa3;!wa':!|>[!w1?G!w1,8!w62!w10!#4O,fC!w8%!#`3$f;!w1,k!w6Pf7f3!w1%l!w1%a!w1&`!w1A:QCtp+02=O3f!#Xs0!s5%SCu!w-9<!#4C<<!w'';!w'Y!#4;kM!wV,>!u[$p!~M';!wV0!#4X,!#4;$7!#4;$6!#4;,!#KI3p!#4O?!#4;'22!wV%g!wV&f!wVA@p+02A!#4;%C!#4;&e!#4;3e!#4;9B!wS3B!tV'Af!#Ac~!#Ac/!#8adEp+023fA!v_$f=!#8a[9f5!#8aW!{K&=!#4/0?!,<6-!,<&3!sZ&!,nK,SCv!#JU,!#8E?!vV6J!vV,;!v[2!vV0!#3l,fF!v]%B!v]%>!vV,n!v[Pf:f6f2p+01o!vV%d!vV&c!vVA=QC!ta$@O3fX!#3T0X!#RN<?!#3Q<?!z|'>!z|Q!#3IkQ!wK,!vs$!zP$@!u+&!wK-!#3f,!#3I$;!#3I$:!#3I-!#Et2p!#3]?!#3I+6!wK%k!wK&j!wKADp+02E!#3I%G!#3I&i!#3I3i!#3I9F!wK3F!tV'E!#3I~!#3I&!wC-L!wC,!#7a,p!#>X$!wC-!#3X,fH!vO$f!u{$5f@!wC,!#7aKp+01gf<f8f!wq$1!wC%f!wC&e!wCA?!{:&@!#3@0BO3fZ!{w1!s5$SCw!{z9!%2t,SCx!wX3A!wX'@!wXKQ!#;[_Ip!vz$Ep!vz$A!#;[[=f9!#I]%!#;[51!#;[<QCxp+02CO3f[f1!vd/!s5+!$p%$1O2!vh3B!#3d<B!#Aj%!#;bJ!#3\kU!wJ,Fp+02!vw$!zq$C!wJ0!#3y,!#3\$?!v]%>!#3\-!{d-p!#[]5p!#[T1!#3\':!wJ%o!wJ&!+^X@2!|f$I!#3\%K!#3\&m!#3\3!+^^92J!wC3J!tV'I!#3\~!#3\&!w=$O!w=,!#7i$p!{k+!w=0!#3n,fKp+029fGp!{o$C!w=,!#7iF!{k,f?f;f!vg$4!w=%i!w=&hQ!'O11!$q{$!$~f+!#9i-!t~$!ty0!}t-fL!u$%!wp$9fD!ty,4!t~Pf@f<f!yf$5!ty%j!ty&iQ!'B?0!tt$!#9o-!}$&!/Na,SCyp+02GO3f_f5O3SCz!}r,!s8$!}r,5!}r5F!}r=Ff7!#:3MSC{!}un!$8U+2Jp+02Ip!|/'G!wc0!~:-!}u%C!}u%B!}u/!#:x2p!~1@!}u,>!wc$23!wc%22!}u2SC|!}x2!y5$M!}x&O!}x&21!}x3!s8-!}x1N!wI3N!tY'M!}xISC}!}{]!su'!$mQ$!uM-C!yB&D!#<`0FO3f^f4!#8z-!s5+48!z#,Cy!uM3E!'1K%2D!#8dJNQCzQC{!yvk!ytVU!v$$fQp!yt$M!yt\IfE!#N3$!yt7!$l],Q!yt$!x>_f0!x1,F!x1&G!x11IO3faf7!x1/bf8!#39-8!#394I!#39<If:!xG%H!xGG!tC,cf9!tC/9!tC5J!tC=Jf;!#;,K!yWuNp+02Mp!~\'K!yW0!yt-fY!wF$!y^%FfQ!yW,!#9t2p!yk@fMfI!#DU$B!yW%7!yW&6Q!%wr1C~!ttV!zi$G!#6C$F!#6C-!ttR!#6C'!tt7!#A:<Pp+02Q!#6@%SO1O3SD0p+025!#6C35!#6C9R!y6+SD1!y9&R!t\'Qf!#A@~!#A@$!{9%ef;!{9/<!{95M!{9=Mf>!t~%L!{9G!t2'=!t25N!t2=Nf?!#9RI!|CuR!wR$!x_+O!zM0!zj-f]p+02K!|J%JfU!zM,!#IF,p!#V85p!#V/1QfM!#My$F!zM%;!zM&:Q!%[70SD2!ttV!|C$K!|C%J!|C/!ttR!|C+!tt7!|C=Tp+02U!|C&W!#?]&9!|@49!|@:V!y13V!tV'U!|=ISD3!|@`!z}%?!z}5!/cR-D4!tu3QfB!tu%P!{$D!&-Nm!y2%U!w?+Sp+02R!y20!yJ-f`p!|z$\p!|x$X!y2,!#?V$p!#QW5p!yA6fTfP!#KE$I!y2%>!y2&=Q!&%39!tqM!z}$N!z}%M!z}/!tqR!z}+!tq7!z}=Wp+02X!z}&Z!z}'<!z}4<!z}:Y!y-3Y!tV'X!#8<~27fY!&%-e!wr%!wm-p!{^%!wr-!wm%p!wk$_p!wk$[p+02LfW!wr,!wmLp+02>fSfO!#T#$H!wr%=!wr&<Q!%}f9!tqT!ye$L!ye/!tqR!ye+!tq7!ye=!xq$W!ye&Y!ye';!ye4;!ye:X!ye3X!tV'W!yeyfU!%}c\!wa%!w\-p+02P!wa0!w\%p!wZ$^p!wZ$!uv$KfV!wa,!w\Lp+02=fRfNfJp+02G!wa%<!wa&;Q!%z@9!tq[4!tq\!yT+!tq7!yT=Up+02V!yT&X!yT':!yT4:!yT:W!#ET,5!yW&W!tY'V!yWqfQ!%z<P!#@jW!#B`j!#@jM!#?4DfM!%sCJ!ud%!u_-p!#G<$!ud-!#M,,!#==$JfXp+02If!%`T+!u_Mp+02;fPfL!#a\$E!ud%:!ud&9Q!%or9!tq~!tq<!wW&!tq7!|/=!~#$T!|/&V!|/'8!|/48!|/:U!#6]2U!tV'T!|+afI!%olA!w-%!w%-p!#NC$!w--!w%%p!w#$[p!w#$Wp+02HfS!w-,!w%Lp+02:fOfK!#iR$D!w-%9!w-&8Q!%lC9!tq~!tq>!tb$!tq7!xy=Rp+02S!xy&U!xy'7!xy47!xy:T!xy3T!xy'S!xyYfE!%l?5!vu+!vp-p!&aB$!vu-!vp%p!vn$!u'$Hf!ta$GfR!vu,!vpLp+029fNfJ!$+]$COOSD6p!vp%!uW$7Q!&d]0Q1mQ!sH6!wB=Qp+02R!wB&T!wB'6!wB46!wB:S!wB3S!wB'R!wBQ!%l]-C~QC~!tw+!#ZW&AO3SD7!td0!s;&8Q1NQ!%jF$!#ZI,!%jF$!#ZIDSD9O2SD:O2SD;!%jF'C~!+x-$D7QD;g03\8!'|k4!#\U%O2SD!+w=+D!+w='!#\y%QD4!v7$!vy%5fkfAfnf9O7QD7e!t1$8QD:g03]o!uM+kfAflf5!,}U$CJQD9f!tH$D1g03_V!{D&O2g03`6SD!-xq$1!s='3SD>Q7xQD>O1O2Q!sE+2p!xS$3SD?!sE$?O!vL'TfEf!tm$Sf3!vL%!s,$;f3O1O6!-O<+p!}X$3SD@!%hO'!&kM$!#@3,H!#@3@!%hO4!#H9$!,_m$!sw&SO2O2Q@R!#HZ&!#Tv%!+Wl-D!|O$YO3SDBfqf!,0O%!#I,%O2SDC!+$k4!#Bu$!+j@$!,9}8!sC2!+w`0!sC,!1il&O3O3SDDp+01Cf?f;g03`!uD%Q!tn&QDCQ@_!yO&!+Y#`@0!+#<'!s7%?~Q;B!+X7WOQ1eQ@4!'Jk'@3!'|T%!{y$!%nF-2!+WN%2!+WN,!sf&!uP$!sf%!wB&QDA!'}F'eO6Q@`QDBQDC!'|E%D!+gV$!'|E+2V!#:q$W!wb/!wO,!w<-!%mq'4f0f3O7i3I1!s9%If0O1!{5$@O1f5f4!w2F!%<]l!%P7%D!%<]K!%<RV!,kC%!+->'BGO7SDE!%=N_!%<y$!sz3F!%uEQAF!/zN,N!%uQ$2O2SDGQ3XO2SDH!s=%Q@[!+,T$O!'Q$$!z$%!#7%$!#7/&!z4+!#UI$Wf1f4!%uT&O2i3J2NE!x`$Jf0O1i3K1sn200113K00021113I1113ApB213Kp!%sxCi3L5RECS3!sQ$Li3M3MI2!s3$M!%p^$!%p\'10121!%p\,si3N3WM!sS%N!sSEO3MU!sS%O!sSCfP!-|n$!s2$!sR&11!sR9!s+$1!sx+!sL-12X!sL12!sLH3!sLH4!sLH5!sLH6!sLH7!sLH!%p,$!%t\nCiO3Q!%;H\!s-&8!/o[$!tdd!%>%2p+!&Qz$p+!&jL$3p!&Qj'!&PmN!u+7!}L+8eO!'=B$!%|OAn0112o01!'~j$f0!+KW$!sJ&oODi3P!|{$!%D&$PQ@B!/,=,@;!/,J62>p!%6_&X!+nN%O!/,s,ODi3Q4Heqm!sy$Qi3R2m!tD%Ri3S3WM'!s3$Si3T3WM!u0%Ti3U3MU!s@%Ui3V3dWD!s3$Vi3W3MU!sM%W!s9'X3dSC!s3$Xi3Y9diet_hull!s9$Yi3Z3dHd!s3$Zi3[3dH!s@%[i3\3dH!/K2$\!sf%!sY%!sR%!sK%!sD%i3]2C!%Fm$]i3^3MI!tl%^i3_2HB!s2$_ODi3`3sf!#53$`!s+$Qi3a2m!&%H$!t8%S!s+$T!s+$U!s+$V!s+$W!s2-!tV<!sDF]!s+$^!s+$_O!vV%`i3b3sfE!s3$b!s+$!tO%W!x8&7]!w|1!sO%!s-,OD!s2'!y`$S!s+$U!s+$^i3c!yL$'!s5$ci3d4RECi!s4$di3e2QM!s2$ei3f1Q!s1$fi3g2m!&+u$gi3h3t5x!s3$hi3i1q!s1$iQ1!20U&3xQ3{Q46Q47Q48Q4:Q4;!/MW%!&%0v!1ph$f!&$|+fdfcfbf6faf5f!&$m'!1ph5!&$O%f\OOfQQ21f!&T,=fjfkQ2vfmO1!${O-!${C3f!&Sl/fl!t/$k!#Y6`!#5jJSD!$[u%!-o]&!v1,\f[!1pF'!~f$fbfc!%}r'SDJ!1pJ'!+gW$c!s=%KfX!s['If!,Ug$SDLO2SD!$5}%!1p_4!1Ls'2;f!2eJ$4>f8fTOOfIQ4xfHQ23f7!w&-!'5LP13g!s+$h!s+$iQ!#z5,f[!$&15SDNf=f1!#F@[DF!#DB'DE!&9nTQ3\f1O2Q3cO2QDH!#Bz72f]!0m^$!#Bu$pB!+F60DNQ1Vf[f@f1f!+Fi/!yW/!-vo%!+\\v!yc:f6fYf5f!+\A'!xx7!|n&!xj%21f!+[r=fbfcQ2vfe!|n$!+[f0f!+[c6f!+[`/fd!t8$!+[Z~!+[Z,Q1n!#3O&!v4,TfSfR!|q0Zf[!|q-O!-nN'!|q%[!s=%P!2S,+If!'YO$O2SD!$9<%!3$35B!w$'OOfAQ2Ff@Q!-r@K!,|L7!+Je0!,<S'DR!+JE<!sI'S!+JK%DSO2O3SDTQ@iQ!+JA7!st$!+JA,p!sA&!,<5$Q4BQ@lQ4e!+J+%4!1Ig$DUO4SDV!1ZeH!-yg&DQ!&4W,!&1%0f!&U@&SDWO4Q5o!sh1!sL'!+}c'DX!sz'O!&3}3fB!&2b-7P!sq1DQ5>!sW3D!s}+YO!,Gh;f!,KH'D!,9V&DPO!1,j$O!&4z>5!'#52f!&Y,&SD[O4Q59!t>9!,<>'D\Q5IQ5<!t4$6!v92@Q5R!s`3C!s`+!+9:/!sL2!,F<'D^Q5\Q5F!#P:&f!+O>%!+88%!{X$O3SD_!{u'J!+R@9}O1SD`O1SDaO1SDbO1SD!1P^'SDdO2SDe!sk4!s%-!sc%fO1SDgO1SDh!sc,iO2SDj!+P]1Dk!|r2!+PZ1DTO2SDlO!+PZ02FO2QDl!+PZ2DT!+PZ@!{U$O4O2SD!1OK&jQ5l!s^%DmO3dQ!+PUP!-%'1If\!#3k'n!|8-D^!xe0@!s\1eQ2>f[f\!&=e-D]!yA$5!-9V1DQ5VQD!'U]/D!'UL5f\!sm&!z0%!{@?9Q!}e1DX!zL$]!}08YQ5>Q!|p%!zP'DZ!{@$O!z8+Bf0fAQ23f@!#:&,!#8&$!+NP&D_!+N7%2F!+NP+DUO!+NP+2F!+NP6DkQ@yQD_Q2EQDdQDi!+NK%DU!&9[%Dd!#j/%1QDi!+NK+D_Q3SQ!+NA1Dn!{z$f0!+NA<f^!x<&!sP,!#H9$!+N-v!#H$%!&[#+!#>Z%6f]f5f!+Mk'!#H1/!#>Q&!#>I$XOOfMQ21f!+MD=fffgQ2vfiO1!%W2-!%V~3fh!#>@/h!t/$!+Lx~!+LxP]!}-3_!}-+o!}-/XO4!1sX,O!}-6^f_!}-0!,$k%E!}-36oQD!+Z$/5Y!}-6_!}-'S!}-B7PQD\!~?0FQ59!/'6'!,Xx1<Q5o!#3K$!#8X+@Q5VQ5J!}-+!+J:+DeQ!#6e2fD!#|e1O4i3j3K31pB113j!+J89f]!{g/SDp!+J$/wO!%y2'w!+II&xO2SDqO3SDrdSDsQDr!&Vu%Dq!sO$!+H|0!t6+`!#Lm%t!x2%uf0O2SDv!+Ih1w!+Ih6!x_$1wO2SDw!+Ih-Du!t?/f0!sJ&x!+Ih3D!16a$SDyQ7?QDtO1SDz!t6/Dy!sb&{!t-%AJQ!+GR+fb!#nT$7:O2SD|Q1wf1O3SD}!v9&!s9$O3SD~Q7pQDL!++z%OQ1WQDL!+0{15!19U$SE0O!+Fc34!00'%!+0X'5q!%~>'Q7{!sb'O2QE0!+FI0!s@&!+FI26!t;'1!&83$E1!&#R/Q80!sI'!+0W27R!s`&!&#-%E2Q!+Eg2!sI&!+04/9|!us&!0G<0|!sP3!vu$i!y$%E3!sD%E!&aw'!+/S%!s?&SE4eQE!-%8,!+D/~!+D/3HQ3HQ!+Cn,SE5!&0J`!#qU$>!|m'!&Bn&E!#q^+!+B7gf!+Tv$Q!+A}6wO3Q!+APH;!0VI%74!s1'fkf6f8f!+A&1f!+A#Ok7!0eV$!#eP$k!si&!+@}$!/v8%:5g03bPSE7!/yc/!#LP$!s/$O2O3SE8O2SE9O!1d#4!1EM$E:!~g&oSE;!t%&40!sS+Q:5f0Q!sf$!sP,!/wb21W!sH$O2QE!-s/$=QE!zU$!#53'!1{v'0O2SE=!sU&SE>Q6E!se+!1^d&E>!t:$!1_e&:5Q4!tQ-eQE7g03c5SE?O6!,[3%E7!,[3+E8O3O3SE@Q6D!s?$A!s9%!t,+@QE:!1y[1!1uR2!21A=wQ7Q!#9d$SEA!#:y3!2;&39{!#:k$!21`<6p!ss%BO4SECO4fKQDe!1qY$I!#SzA!,iJ7>Q!1g5$!#K8%EDO!#S\2EE!#S\%EE!y:%F!,i-/!-PE'1JQ!sd$!#S\,W!sA,1a!sA&E8O4SEG!#SK/!v9G!s2&!&]D&E:!#O/&EH!vR'EBO4!1u2:!s%%~O1SEIO1SEJ!uX+2SEK!v_2!#Mg1EFO2SEL!#Mg1DeO2QEL!#Mg2EF!#Mg@!uq$O4O2SEM!#Mg-!s^$EM!,hdV!02C16!2DL1!1t`%6rO4SEN!1`E;!si0!2CP$EO!zP&O4SEP!wj3!1sN5}!wQ%!t0+!1rs3!{t%SE!s,$fLQEK!1`o$J!#Lh3t!}1%!1r313dXSERQ1z!#3:%SQ!#4W,ESO!0#,-=QESO2Q4k!{s$<g03fASETQ1Bg03fkSEUQ:BQ1zO1SEVQ:BQE:O1O4O3SEWg03gWSEX!t8'!~n,WQ!tC$!1k[-!1gR'!vBG!zm'tQEQO4SEY!u~9!}z7!,&64!,&K4!#_H15!2Xf$EZ!~%%[!~2'\!~E5]!s95^!~X'^!~X%_g03i@QEU!~?&!/Qn-!sf$!~Z-s!sA-\!sA0!#38/Z!sA%SE`O4SEa!#_B5!zq>E!+m33!x`$!~u%bO!#Jn'!w'&!~u3>Q!~e1c!zJ4!~e1_O2SEdO2SEe!~h0EKO2QEd!~h4_!~h'SEf!~k:a!~k+g!~k0_O1QEg!sa$h!~nT!/\=17R!~n1!1gj%7TO4SEi!0<#+!1fx=7!'t9$Ej!0=a;!1fX4!{O%SEk!x,,!1f$4!#3e+lO4fMQEc!#T9$K!~n7WQES!~n0Q:5Q!#@`12?!#@`%2?!yn%mO2SEn!#@`62?O2SEo!#@`+p!#@`;nO2Q!sP,!#@`6n!#@`$!1z/&EoO2!sG,E=!sG&SEq!#@R&n!#3[-q!t+$!#@R1!tC'eQE7Q!#@M:m!#@M$r!#@M,mO3O6SE!2ne&ErQEo!#4`$SEt!#4c%!+$gv!/i0%!&<9+!#{Q%6fef5f!&<&'!0Io5!&;d%f`OOfUQ21f!&;[=fnfoQ2vfqO1O3f!+#s0f!+#p6f!%{}/fp!t8$o!#{I~!#{I,E!'a~0!|}>EjQ!#4a&SEvQ23Q!{y;!#CeE!#8f-a!#7t&w!s,%x!#864y!#86&y!|B%z!#Ch/!2js-!sd$!#Ch9^O1SE{!sh%|QEmO4SE}!#Cn0v!#3=+!~vA!s2&!#7}'!#]9&SE~!vB%O4SF0fM!#Cq6>QEIO1SF!uW,F2O2SF3!#3a3!#8,0zO2SF4O2SF5!#8,0cO2QF4!#8,3z!#8,'F6!#8,9}!#8,&F7!#8,/zO1QF7!sa$8!#8,S!/ad19|!#8,0!0Of%9}O4SF9!/l`+!0Nw=:1O!v@$:!zA,F;!#802!0NZ4!#80%F<!{;,!0N&5!2_&+NQF3!0MS$L!#8,6rQEo!#8,'!#4T%EuQ!xU$!x'4!#yNB!#A>31!#A_4!#Az75!3l:$F=!|10F>!s3/?O1!s$ASF@!|a&F@!{w$FAQ@ig03ilSFB!#At5!sy$!/m#,!}%-!tI$!#z3+!#LD2!u+'2LO1SFC!tV3D!#za%FD!tV%EO4SFF!}L&!vy$!,Ed&j^SFGQ1<QESQEoO3SFHQ4x!#Ak5!|g/IO2SFJ!#tO1FK!|xAFAO2SF!#Mf2F3O2QF!#Mf3FA!#Mf@!uC$!|r%!#Mf/!s^$FM!#tO;!{G/!{$A!#3y-NfNf0!{&;!#qc&FH!#qJ%F3!#qc+FE!#qc,F3!#qc6FKQ@yQFHQF2Q4wQFI!#qc%FE!#gf%4wO2SF!/B>&FI!#qf+!vP,eQFHO3SFPdQFPQ4N!s;&3S!#q?%m!#>8v!0a,%!#>8+!2RS$6fgf5f!&J''!0$O3Yf!&Ie%fbOOfWQ21f!&I\=fpfqQ2vfsO1!%tP-!%tD3f!&,[/fr!t/$q!#>/~!#>/,FQ!#7gD!0#31E3!#7g0W!0]d-!#IB':8O2!#y[%SFRQ!0$92D!0_&'FS!#86,!#Up0!#q$$i!u_%SFTQ!#M;-!t|6M!/}a&!0b/0=!#Q{&!0a\19{!0a\&!|Q-:Q5Q!|Q+SFUO4SFVfO!#q1%0Q4xQ!#3G2fNQ23fM!#q1-!v|$o!#8e%lQ9zQFNfNQFJ!}B2!#8e3!#8515!#6;3!s%;!#6\,!3}i$!s$CSFW!s95X!#8U&X!#6}$Yg03kKSFZ!#Aw5!sf$!,VR+1>Q!3QB$SF[!#@o215Q!3|t0SF\Q4CQF[QF\!t8%]O2SF^!#87&N!3bm+!$-F-5QDbO1SF_!sn,`O2SFa!#593!#7g0YO2SFb!#7g2JO2QFb!#7g3Y!#7gA^!#7g'c!#7g/YO1QFc!#7g5FVfOf!y<6!#7+&!#6b%JQ4kQF[!s2$]O3O3QFag03l7SFdQFIQF`!vN$!/Tx&!up%eO5!#6P$EsQ!#MD'mQFQ!tD$QFa!tE2!#H[B!s/$!#HI%F!-O;4F!,]6&F!,]6$F!-O;0!#>a/!,]+&!#H'&Fi!#X|5!~y/!~h2FT!}>+Q23Q!}A%j!3i2'!yy/!$4/,FkO2SFl!w44!y#1hO2SF!2Zd2FaO2QFmO3dSFn!y&1!,\p'SFo!y,:i!y,+!-N</!sa$Fp!sa$q!#GbS!0'B2If!,3]$!#7$0:!#52-!#H=1:!/&~$!$#,$SFrQ!05#2D!04n'Fs!wF,6!#706j!#70&t!0p1D!0&Q&!#8h/U!#70&!#8]1;Y!#8]&!#70,!#7`$!#70'uO4fPQFlfOQ23fN!#H`H!{p%jfOQ!y%4!#6yr!sM'F=O1SFv!|I3!s$7SFw!s95x!|p'x!|p%yQ!#6|8w!#6|+!#6o2!#6u-P!t05z!#6y&z!t0%{O2SF|!#6y&jfOQ4x!|NByO2SF}!|N3lO2QF}!{Q$~!|N1y!|N+G0!|N:|!|N'G1!|N0yO1QG1!sa$2!$<j>!{A/!{02Ft!#3P0!ya$f0!y`;!#78'l!#78,{O3O3SG3Q4xQFdQFkQ4w!vc${QFOO5SG4!#7-$!$/2$1S!s+$!--7,2;f0O1!#y`-UQE<fif5!#_='!sO+!0Zw$1=e!sS$!-=Z0;!0jr$!s8$jQ1ZfoQ;U!#3OE!0D]0;W!#3H0!06,%;\!05U-!0C9=;_!sf$!vt/!t<0!0BX4!#py$!09K+!0Ab3!#K}+fQQ4x!$[T$O!#B34f@Q2?QEofNQ!1[BC!$tIV?Q!12=-!sSA4]Q!12j1!$'<9!$0e+2!1k{$!/0r&O!1\;+G5!yS4!2Mf4!$R-&G6Q2:!4=Z$!yc&!sb&p!sb,G6f0!$4w&SG7QA6Q2:Q1SO1g03m]O6fjf6O6fDf?fJfBfAO:!#tp$!$c`'!$cZ+!10Q'!1+H$!#FL8O7O4eQFH!si9!s-1!s+$!'hx$j!$+M+!s2%!s8,013j!#3M%Dp!'gD$!$9%:Dv!'hx1!$8Z-Dw!'hx-!$8G-Dx!'hx0DyQ!$8&,D{!s^%CQQCRQD}Q7xQD~O1!#9U%gQDI!}/B!#nX'D!3-F/OO4!1+],!+5R&DJO2QDXO4O4SG8Q5!2W\4X!3@Z$G9!#Aa,!$@y&DKO2SG:!~+$!#=2?!3>[%!1,1,JQ5^!$'2%Q!3N$2?Q5TQ5@!#=2/<Q7PQ5:!#=2%G;O4fIQDj!$\Q$G!#ECO!#<65!#<K-:O1SG!31;%SG=!#:l3G>!s95?!#<1%G!#pb$G@!#E{;G>!#gF0!$Y%,!t:$!sA&4A!$Y%%!s/$!s{%AO4SGB!#FQ5!x#/!wn2G!-DA'!'bd01eQD!-$^$SGCO2SG!$WS&!x7,!w&&!#M'4!$SF+O2SGE!wI2!#=O1G@O2SGF!#=O1DjO2QGF!#Lx2G@!#Lx@!ut$!#=I$G!#=I-!s^$GG!$+IE!3A:=K!#E9<P!|H1T!$'+%!|=-Z!zi-]Q5^!{y&SGHO4SGIO4fJQGE!37s$H!#Dx5!#tg$D!-jC,GA!#>>$JQGD!-iv%G!38~'!$7g&!~A$!$G5%GDQ6D!si$A!sc$Q6E!xR'!34U&!-Hk0fcQGC!-H_bD!'Kx+@HQ@F!-H8Rf0Q1eQ@I!{L&!$=n$f0fd!-Gu8fc!u`$!#@20fdO2SGKQ!#@0'iQ6a!xi4!$9;?!xi/!$8D%GE!$4c3!#Y]1!3K3$!yuM!s2%!}?'G!/Y^0SGL!}+$!yB:Q4!$9iN3!#SO,SG!#Z<3SGN!#4_&N!#3b$O!$9i;!sd$!#4_+!3KQ'65!s<$>:O4SGP!#4D/!u@%!|PA!v',K!u{+Q5UQG!#pA$GQ!3d|:DgO1SG!#Zz'SGSO2SGT!|i4!#440OO2SGU!#441GEO2QGU!#443O!#44AP!#44'V!#44/OO1QGV!#44E!zIA!y=1!{H%eO2SG!'s&0SGXQ!$=kD!$9#%!$=R,GT!{>5!#4504rQ>CO3SGYQ4r!#4&&Y!#4&,qQ1WO2SGZO2SG[!sK96!1w4$O2QG[Q!3K0'!/\h&!si&!-w?1GZQ4qg03oIQ4qO1!-vr'!|~/!y0$!x^4Q4!$olR!#>C-!s21;4!yo%!$7i,SG!$7c3!s$3SG!$7s&G!$7s$G_Q@iQ!#t{7G!$7q1JQ3dO!#u$,G\!#u$0KQ!#tR$!-ef$SG`O4SG!$7q&!v/$!#pf%GQ1<QGKQ1tO3SGb!|P915QDaO1SGcO1SG!3<5'SG!y{$f!#>05!|}/gO2SGh!#u#1Gi!}6B_O2SGj!}63TO2QGj!}64_!}6B!$7z'Gk!}60_O1QGk!#u#;!|>H!}3+w!#4E,!|L,f0!|K;!#u2&Gb!#T{%GT!#u2+G`!#u2,GT!#u26GiQ@yQGbQGSQGeQGg!#u2%G`!#eU%Ge!$go'Gg!#u/+GbQ!$go-!xq&W!xq$!$go0!sA%!#3V$gO2!sH,!#N$0!v?/!$%U=F!#E08fhO2SGl!#D|3!s|/!1Q;=F:!w=,!#yh=;Y!t&'fNQ!$bB&GfQ!zW3!#P=5i3l3K17pB113l!$bB'!v:/f!v:&SGm!$b:/!-C1%!s1$!$ac&tO2SGnO3SGodSGpQG!36'&Gn!#OX+!46^1i!#SV$qf0O2SGr!$b/1s!#PS,!s_+!vo$1sO2SGs!$b/-G!#QE,!46[$!sJ$t!$b//fiQ4TfiQ4Ufi!1>g/k!,p&,fiO2SGuO1SGvO!1>g0k!,o|5Gu!#48$w!1>gEkO!1>g&kO!s<$!1>g?k!tA'!w<%!s\&2O<QGvQ2`QGuO!,o|JGuQGu!|A'u!0Ab%LO4QGwQ3_!1A7$!,os%!0d8$!1>g/kO2SGxO!+&Y0!s7$!#Xw%X!s7'SGyQGx!'v7,Gx!+&Y-Gy!+&Y+:z!ul'!#H?=!'gLC!41pDSG!t7%!#[K$!x'%!z-%{!%5=$G|Q!41C0SG}f0fnfPO2SG~!#HJ$i3m3z1!1mS$mi3n3H!s3&!'aE$!41=,SH!zt/fi!zG%H1!-3V74F!+H,%H!4c3$Q2hf2f1O!'g8&H!s8$!sI$!sX,!-3J$H4!-3J$H5!$aZ%H5Q2hf3f!$fh'g03oj!-3DDpB013ASH6!tk&H!#KA$!-3?&H7f0fkQ1sf1O3SH8Q2h!s5$!2;1%=Q!$S&$!#bz%yO2SH9O2SH:Q1!$S5,!sJ-!#o6$mO2SH;O2SH<O2SH=!$SU1H:!$SU,QETQ1BQEUQ!$SC$H9!$SC%H>Q!$S>$H!$`5-H>QH!$_-0q!$-Gv!0=?$!'>|+!$-X%6fkf5f!'H7'!43u%!1/x0!$-G$fOOf[Q21f!'>F=ftfuQ2vfwO1O3f!'G\0f!'GY6fv!$-P/v!t8$u!$-P~!$-P,H?!#?;0!s+;7Q5Q!$BB$H!%&L1Ifm!#Z&$HAO2SH!+eH-7Q!#j?/!10R3<C!$xw+5WO4O4SHCQ=h!tI1D!0zA&SHD!#=\+!$05'!zL%!37=8!zr%F!#KA0HG!#`y;;XQ6!t7$H!0}g/!38l+7QHE!#={+!0}S1;v!0}S+!#>1&9{!0|;0=!vc&I!tY%JO4SHKO4SHLfSQGf!3`T$Q!#J8'E_Q!$XE7!vE/!v42!v%5H=!#@`3HKO4fS!#GT6!3]0+2SHM!t^2O7Q!$X+1Gf!$X+&SHNQEfQ!$W8UHI!yh3n!yh&O!#q-/9{!w:/!1'24<H!ye-:!w#%PQ=p!tA1D!xT,Q!vW-!+l$5fnO2SHRO2SHSO2SHT!#}^D;a!{[$SHU!{^0!1n=+7QHT!yW,!{Q2H@!1&l'!yW+;Y!z=05!-Py%HV!uV%!|D$fTQHM!3M7$R!#Rw6!#7;:<!#7;$QH=!#~F&<7!tV$!u}'7{Q1yQH!-In$HXg040JSHY!s;%!#sW}!$wX%yO2SHZ!$w[&H[!saAHZQ3@Q!4J\$4`Q14Q1RO1O3SH\!#sxM!tC%]Q2hQ1y!3>N&!xm$^!#t-/H!t6$!+Bk2!2<E-KO2SH`!2<@%q!+CE:!sX$H`!-ta%q!+CP3SHa!+3?-!#BHN!wF[@Q@!1Oc'Hb!$}IA>Q3@Q!w$-!#CcBQ11QG|!#Ek+!|x%1O2SHcO2SHdQ2hQHcQ!w5%!#Ck-Q!#C`&!|I$!#>w%XQH=!#~31!zs&!$c^$1!#e,&s!#?7v!0UT%!#?7+!1H>$6fmf5fl!#?7'!3XB$!#?;0!#?7$hOOf]Q21f!'MY=fvfwQ2vfyO1O3f[!#?70[!#?76!&~E/fx!t8$w!#?7~!#?7-e!#8?E!#>H1Ifo!#8?%f!#8?/;Y!#5z-!#?_2eQ<K!#8?,!#nr$HgQ=!/h21D!#7<+h!#8?,V!#8?5oO2SH!#RA$H!$iD+SHk!#8?<]Q9{O4SHl!#:8/!$Fz+7QHj!#8?,!#:'0HI!#:'&!#8?,b!#8}/5C!#8?%m!tY%nO4O4fUQHM!$d6$S!#lP5<7Q3Sg042<SHo!#<;'pQ3!5[#$!#L<,Ho!#Kq%!#LY$O!#Kp&q!#Kh%C!sO-!sA$!#TK%!#LY$rQHq!sF,3!517'!#L;&42Y!#L;%0!#L;B!tg&Hr!#L8-f0!y/$Q!#Q%W!#rYC!30{&!#OT$s!#5H't!%3sH!%|D$!+;0'SHu!#5QF2h!#X7%Q!4u}$p!#5:0f0fpf!|s$212aO!%^f$s!#5E$!1{N$Hp!#5E$!1{\-11!s/$1f0!{-&!x^$v!s;%QA:fpQ1SO2Q4!$U@$1g0439Q1If!4s[$SHwO1Q1eQ73Q1ug043VSHxQH!1F/,SHyO2SHzQHxQHz!s>,O2QHz!1t`0!#][/1!s41QHv!#PD/1QHiO2QHo!~_&!%q}-!#WN$;fnO1QHRO3SH{eQH{fE!wz$!%kC&!ut&zQ!11\%3Q!4t#&<i!&0p1fr!11%&Q!4s-$!#6/'Q1efv!uK,!#NM15!#NM'!%bj7!4rv6<nQ!1/,$1p!4re+[f5O3!#7]%\f6!#cB'}!#:8v~f}f|f{!#:8+!0i'$6fwf5fv!#:8'q!1[h&!$qU&f!'Jo%frOOfgQ21f!'Jf@!0dd%!%y<%DO1O3f!'Jc0f!'J`91Cf!&=R01Cf!&=R$1B!%LF~!%LF01n!0l5&!vI,rfqfp!#9\+=!%KU&fo!#8{/!{x$|O2fn!#:f+!0;+%H}O!575&!4cS%!#>>-!sl';!105$!%mJ$jOOf_Q4xf^Q!%mJo!3a_%;fpO!%?_&!|K8u!|K02>fufvO2SH~!|T3tfv!|T=x!|T:x!|T$w!|TB=4f]!|3-^!|3,p!,BI$!+xXw!{$$@f~f}!xq,|f{fzf6fyf5fx!|<+!0rI&!|@/!|<%tOOfiQ21fh!|<AC!|4$!|<&F!|<$g!|<1g!|<:E!|<3E!|<'D!#C`~!#C`,I0!|?&!0uR%!vL,tfsf!1QW,==!$An&I1fq!|B0{O2SI!s@$3!|q,If{!|E%I4O2SI!'w\%!#4>'!|L-Q4R!|<%lOOfaQ4xf`!|<p!u`$pf0QHvf1O6!|;<t!#9`0k!|23s!|]$!|2:w!|2:w!|2$v!|2B<{f\!|2-]!#9?,~!|/z!|&$f|!x^,{fzfyf6!~4$w!|++!|&5i!|+&sOOfhQ21fg!|+AB!|1$!|+&E!|+$f!|+1f!|+:D!|+3D!|+'C!|+~!|+06!|+&!0~V%!vL,!#P1%!|++6!|++7!{j+!|+%zO2SI8O2SI9!#9b'1Ifz!|+&:O2SI!'f7%!|&5faQI9!|+%kOOf`Q4xf_!#9Bp!$c|-v!#@Dv!vZ9f6fpf5fo!z$+!ur6!z$&!up%21f!'lg=fyfzQ2vf|!yw$^!yw1^!#SV6{!}^0{!t8$z!yn~!yn0<!#Q/6!s+57Q6t!#P8$I=!#Sd2!0VY$SI>O!#Sd/vO4Q=!#Q_&Hm!s\0<\!sR$!%<0$SI?Q=s!t>1DQ=hQ;bO4SI@!#S\+!#fI1!{=%rO2SIA!{Y%B!#R8,!sO-!#ZR$!sK'C!#kw0ID!#T,;=pQ;VO4SIE!#UM+HV!1gz,7QIB!sr+SIFQ=k!v\95!v\'GQ;xQ;YO4SIH!#TD+H@!$fI,7Q7!#e]%II!tt'fXQHMfWQ23fV!#l,+zQ!%4S1!uB/!t\/!t:5!%#?,IJ!&3a+!$4},!$qO,IKO2SIL!tN2O7Q!%3t1HM!%3t&SIMQF6Q!%3$UI!#ku3s!yv&N!yv0H@O4!uW-G!#Z\3h!#Z\+!$/:$SIOQ=_!tA1D!xR,P!y~-!#Z\6sO2SIQ!yY%!%}W2!y~1!sK&S!y~2T!y~=\!|=$SIU!|@0!#r_+7QIR!y~-V!|>3I=!|>,W!xY-I!zj$!%4t+YQIL!2&J$W!#l85!$k:5vQI<Q!y7$!xm4!$>VB!$Uy7!$>V9!s%+!$k2-SIX!s3/Y!s3,!s$9SIZ!$>e%IZO2O3SI[!$>e;!st$!%4b8!tD$!%4b9!t~'!%4Z3I\!$?-%I!${I$I]O4SI!${I&!v_$!$?--IC!%4U$I_Q4xQFa!$>21I`!|y5!$>2-I[O2SIaO!$>20ILO2QIa!}4$b!$>5/I[!$ky'Ic!$>88I!${P'IdO!$>8,!sa$Id!sa$e!$>;8!{?/!zY/!zH5!$g=,Yf0!zG;!$>,&I!%~v&IL!$>,+I]O3O3SIf!sB,;zO3SIg!$>31I`Q@yQI_QIKQ4wQF`!$>3%I]QFOQFe!$={&I!%~l0!wf&!%9=$!$={;!~H&!~w%uO2SIhO2!%La%!$>6,z!#@Tv!#GE$x!#@T+!#@e$6ftf5fs!#@T'!#Yl0!#@\$!#@T$oOOfdQ21f!'u\=f}f~!#GP%AO1O3fb!#@W0b!#GP9@!#GP2@!tA$~!#@]~!#@]-i!#9WD!#6Q';a!#<T%j!#9h2!/ZX$SIk!#9h0mO4Q=!,tW17Q9!1<W%I!1A13H~!#9y,v!#7a$mQ>!&#S3=kQHIO4SIn!#9y+!#BE1!z$%vO2SIo!#9T$!#lY'!#9y7!sK&q!$D[?!s+&MQ=sQHVO4SIr!#;g+II!#oQ,7QIp!#m},Y!vo:!-bW%IsQ=~QH@O4SIt!~b,IGQ=p!~b/\Q!$E6&!#5[7uf[Q23fZ!#K#-i3o2K8pB113o!$E86!}O0tO2SIv!}O+SI!%~p%=N!#f~&?!$D3%EoO2SIxO3SIydSIzQIy!$EC%Ix!{F$!$EC5!t90wO2SI{O2SI!,z/$I}f0O2SI~!$EY02?!$EY6!wm$2?O2SJ0!$EY-I}!tJ/f!0}A$SJ1!sz-SJ2f0QI|Q4TQI|g0446SJ3!xq${Q4U!to$!$Em,y!$Em-wO2SJ4O1SJ5O!$Em0y!$Em5J4O2O3SJ6!$EmEyO!$Em&yO!s<$!$Em?y!tA'!$Em'!1lN$<QJ5Q2`QJ4O!$EmJJ4QJ4!sn&!u#$<O<fZO4SJ7QJ6Q3_fz!$Ep-zO1O2SJ8!$Es/yO2SJ9O2SJ:!$Ev/J9O!$Ev0!sK%;QJ9!$Ev,J9!$Ev-J;!$Ev'SJ<!,IT-fz!s;%=Q11!$-iZ!$-1Ia!$,vG!$,k+fO!$,`-J>pB213!&be$!$Es1Q!vu0J8QJ:QJ<Q!uK%11QHa!$,1XHb!$'nIHd!#9;,\f0f|f^O!#u5%!u,<4O2SJ?!}=/I|!|i&@!}5%H6QH7!/CV%yQH|O2SJAQ2?f1O3SJBQ2hQ!s6$O2g045ZSJCfzg047GSJDfzQ@k!'#~$2h!s3'1OQ@kfzO2SJE!sB+{!sB/{!s0+!t<$!~L$hf|!sI$g047nSJG!sG&}!s8$8MSJ!/U;%Q!1o[$Q!/FR$OQ2?!#4J/}O2SJIO2SJJO2SJKg048hSJLf}!,2l%!#{D}@kO2SJM!$nw&!&y5XAdQ3aO!0#{CAd!#|AF;B!#|A&JNO7O8SJO!&0/G!3BW&2hf0!x#&!$Oh/1!/K2$Q1NQAhQ1Of2!'#[+000SJP!zi/!s+$!5sr$f~Q1SO2f~f1f`!&xa+O3QJK!wg;!,By$`!3kk/JQ!w|`!%-}$!/5L+JR!&4Jc@!%/t+SJS!su,a!&4BI!3Fj'O!#<#$2SJTQ2hf!%/_$f!,s%:^f0Q99!{i/p!1Nm%JUO2SJVf1f5!w/'!s+$e!#Do$3=f0O1QJF!{{vJM!,w;/SJW!v-+JW!#5DF!~Z%!u{$X!s3&!$U,'!#5U'~!s:%!uO%!uG'!'#-2=!s'$pB213KQJE!ucY!u6-!sH:!$-h-;!sj;HuO7SJY!y#E!vb$X!xl%!$-_$N!u|&!}'$Of!$}C&!y'5f0f|f1f@O3!xa1!#Mq&1Q2:fzO!%6^&!#Gh%8O2SJZ!}>$!~G0QJZ!&A7$JZ!#IT+!sp/{!sp32O2SJ[!sp7!3f{%J[!sp&!#z++A!#p{yBp!#z1,!#PQ+}f|f{f6fzf5fy!#PQ't!#z15!#PQ$uOOfjQ21fi!#q%@Dp!1-`$vp!1qZ$O3fh!#PW0h!#PW9!+B\21!+B\&1E!#PZ~!#PZ+!#PWD!1e0&!#PF+!/RF%J!#iT$!#PF&IjO4!1Xu+=!0Rh3=B!y_,I=O4O4SJ]Q=!,o10!1kv'tO2SJ^QIlO4SJ_!#P?+=!,q^5!#?2$`!#E@$!-Y-9!zc%J`O2SJb!u-+!#P?A!tY%uO2SJcQIsO4Q!1h$'=i!#P-,7QJa!#PF,{!sn0=]Q>EQII!$?E-=dQ=y!%OO+JdO4fbQ4xfaQ23f`!#Oq-!'BV&!#A4&!}&%JJ!|w6!#AD-~O2SJeO2SJf!}4&f!#v0&Jgf>QJVQEofc!#8QY!#@$\@!3PU74^!#8jGNQG{!#@$$!#FF$h!#4B$4c!$=^$!uV%!#5j0!#;f2AO2SJiO2SJj!#9;+!#Rc%!vy&VO!'sB$G!s:,!%Ec,JjO2SJkO2f!%E?'!2,u,!sd%!2,v2!sz&!#Mk'!s<-SJlQJV!#Mp-!3Q<-!#Mu%!/Z9+!$lr$Jk!3Xo8!3X];L!3kO'!,_E-!3Xc'!3YF=!4XO$!,_'3!,_//!4/^sLQ!3X<?!#BoB!4$m-!3Xf_BF!0I]1!tH?!4@C%!4@W&!4FX/!&QRM!3Xq;f2Q!3Xd%!$F4%!$DE'Jm!3Xt+QAhf4!yP+9Q!{#%!,Wm-!#Dw3!3Y-22h!|C&>JO2SJ!1V@$!{40nO2QJn!4-G0i3p2z!,Te$!6T{$}!-%W%@!0H1$fYfTf_fWfVO:i3q2Q8pB013qi3r2MC!s2$r!'=w6!#^j$i3s1!#RI$!%MJ$o!t1$!s2-!s8,013o!#RR%I!%Lq%!#^$:I~!%MV0!#]N/J0!%MV-!#];-J1!s]-SJo!#]1$!#Sr,J@!sa%1!$ON12!%O5%G!#MC&pQ1Of0!+Q~$!sI%4!sI$SJ!$Ob&Jq!$Ow$3!#5/&g04:U!$tLC!-7P&Jr!tS&J!6s9$!-7P&JsQJB!#SK%JAO2!$,l-!w{$QI0!#;Z6!#:v0!#<O$I5!#>D-!#;l2!sJ&1O2QIG!#;4$t!#;i25D!#;i&SJ!%:+,=d!sd'3O2SJv!#<]+!#=p-J[!#=eJ!#?6%QJ!-2e&=|!#i_,7QJv!#=[,!&7|0=qQ=YQI=!#=[-IjQ=_!#=[,wO4faQFa!$;U$_!#y7'FhQ!%lv7!u~/!um2Jv!%\V/JwO4SJxfaQFl!t+2O7QFnQFoQ!%k0C!#BK-!#B01Ja!$js/!#?u%Fl!#?u4!#Dd$!#|26!yL+!tv9QFyQ!%eG'!sI$!$>v&!uA0~QG0Q!%c{@!u>A!vU0!u>$f0!u=;WQ!%cb$!%cN&JLf{QJDQ3qf{!#]U&!s3'1Of{Q3qO2SJy!sB/|!sB%|!sB$Q1Of}!sL&z!#6H$3qf}O2QJG!#XQ$!sL$!#]g-~!#CY+f!#X\$gQJCf~g04;5Q1yQJeO2QH]Q!#fL$JUO!&jF&JjO!&j,31y!sH%!4t}'JU!#ep$!#@]&1yQ!&j=$Ji!sg$Q74!s[$!&#W$!&j=,!s;&!#g;&i!#@-'!/uW%yQ=mO2SJ{!#E4%{!s6$O!&jE,!sI&Q2hQ=m!#gT%NQ2hQ>J!sh&!#9V$!v`%QJ|!&jM3!sI&!u1&>J!uA$!s4&!#C]1DO2SJ}O!&je21yQ!s<%!v'%}!sh04!sh0EO2SJ~O2Q1yO!&js01yQJ~O2SK0eQK!,mn,!-2>4!$m^+!-R-+SK!sP'K!$nh:f!4'w-!4-L2!$]G$?O2SK2Q8fO3!43J%!t,+3!t,'3Q!,{|1!-4`'!43X$fO!4/23H`g04;fSK4Q!#D^/!tI%!3HI$!s:0K!4/[$!4-921{O1O2!42=,!s],hQC`!#EQ4!u+5!vEDH`!s/&!04Z%!vP6J!vY6!$-W/5Q@!5ZS-2!w?%!sU/E!{7$q!u>/!-7:5!s$/!&phd!$r:C!-3L-K5!#EeH!/sH$!$w_+K6!,~{[!tA-Cb!4kBx!$tp$!-6W+!#_9A!srF!4/6'!vEE!-7x,!-&A]H!6`VC!40-F!$xE,!-'u^!'i<8K5!4l6JHZ!-+62@>Q8{!/~hS!vI:[!s_D!#VF??Q3I!vF,!sr+8|O8!0>Ua;B!zF$D!#r$I!#mT,!#f\$!-$XXQ!#9J'!#:9$@?!#:G,f3Q1yO3SK!6yO%!sJ&Hc!sJ%;O!s=&2h!#[A%2!#;M$!#<]&!s;%3O2SK8!+k<$Of5!#<Z0!#={$K8!#={,f6O2Q2hf6!sf&4O2SK9!sZ-!tT%K9!tT%!4h?1!#?M'!sc%5O2f6O2f7!#?J,!#@a'!sI%6O2O2Q9@!#@`/!#Av$!3Ki$Q2?f!to,@k!s3%Of8!#j/8!s+G!&}V5!#>R0GO2SK:O2!#?T%K:O2!s=$f2f3!2Y>%7f8f<O!/zb$!-%H&@kp!1j'$!#fc&!tq&!&~&It!0@'$!#SR$t!#DC%!#Uf+!#`=2!#ugE!#6C9aQJS!{JP3L!#u%K!#Wk2Nf1Q!#`>$!x8$1O2f4!wU:!#W0+99!#m^/jO2QJjf1f6O!-+B$!#u,7zQ!#cZWJN!~%,N!#tXH!3&,%SK;!#Z0$3q!#b\2p+01@!#t[Ty!$$@[!u</!#~/PK;Q!#}R<}!#}R$}f1f_!#yI2Q!#rt2!$&~,!#TJ%!sH/|!sH2bO!#rn,B!#rnyCp!#rs0!#rq+!$wI$6f{f5fz!#rq'u!#rs5!#rq$vOOfkQ21f!,6U@!2<x%!#rq%HO1O3f!,6R0f!,6O91G!#rq2G!#rq&F!#rq~!#rqN!2]U2If!0j-&!#[P,=d!#or-=]!#rn3E!#rn,I!#Yk$!%t{1DQ!#q-&!#U<+i!#[C0IO2O2SK<!&6V;!s+&MQ>1!#tQ4!$E;+7QK<!#[D,!#tD0>0!#\&'!#qy+|Q=Y!$C,-cQ4xfbQ23fa!#qv:~!{b2VO2f?!&7A%dQ!&4{+pQ!&4%&!zq$!#do%ZfUf`fXfWO:pB013!'o,$r!+#2>213!&3V,p!#dhE!'wi9!sJ%o!sr,i3u2TL!s2$u!s+%i3v3SZ!'ra$v!%Vx%HS!'rU6!s+$l!tV-l!s81013lQ!#d>$Gm!#da$!%c_:Gr!&4p1!%cC-Gs!#f@-!%c0-Gt!&4p/fiQ!%\+,H!#f]$QJrQJsQH8Q1OQ1sfk!%Yp&g04<OSK!zA';wO2SK!5rG$SK?!zZ$!&y{/HxQH!/I,-2SK@!%0O'!uI%;w!tj&!{?+Hxf!5u#/SKAQ!s]+!5u&0HxQ!3QM0SKBO!5tz&K>O2SKCQ4TQ;wQ4UQ;w!$Fi/n!$Fi$:yO1SKDO!$F_0n!$F_/:zO3SKE!$FWEnO!$FW&n!$FWEn!t9'!$FW'!/k|$<QKDQ2`!tj$!3}/JyQ:!37U&:y!$FW%OO4QKEQ3_!3ON$!$FT&oO!%eF2nO2SKF!#wf/WQKFO!$FN0KFO2SKGQKF!#w\,KF!$FN-KGQ!-hy6foO2SKHO2SKI!73<=!$6@`Hs!$6@0KJ!#M#C!73Ga!#NL$H!#SuG@H!$H:1!#E#JSKK!$;,+!~D$2!#uj$3c!#K|,Q1I!$58%SKL!#bZ$KL!$Hy%!#ED:SKMf!74;/qO2fqf5fS!#@x-!$IP8!%d+,!}B+K!/h?-2QKB!5~V2!sJ%7!sE5K?!s5&4ig04>7SKNQK>Q7BO3SKOg04>cSKP!s9$0!tH-KOQKB!%eN1H?Q!%\{$h!%\{2!&1<O!$fH'!6LE5K!7c03SKR!$h$%KRO2O3SKSQ7KQKN!&1K5!sd$2O3Q6K!5y9$KT!#p1/!%`n4!%`]=!#>P$K!/P%/;xQHJO4!%^`7!u['DfO1SKUO1SKV!u=+2SKW!%^p4!$g~-KSO2SK!0iv%!%_'+hO2QKX!&#22KS!&#2@!un$O4O2SK!7%>%!$gx$!s^$KY!&1BD!%^\-!%^K1H!6Te3!v$$!#5?$Z!$q-0K[!w74!%^=4!&1B$=hQ!%]I'KW!%]I=iQKNQHB!5u\$K@!'7?06}QHFQ4JQ!66/-2LO1SK\Q!662$K!$m<$K]O2SK^O2SK_Q!#<M373fn!sP%2SK`!#<G0fmQ!#<F173f0!sT&Q!sT+!62B2fm!sw+a!#<8'HFO2SKbQ4TfmQ4Ufm!#<6/o!#<6%{O1SKc!#<61o!#<60|O3SKd!#<6Eo!#<6'oO!#<6Do!t9'!#<6'o!#<6&cQ2`!tj$!#<6J{Q:{!#<6&{!#<6%PO4QKdQ3_!%?l$!#<6&p!#<6,KH!#<+2H!#;[+IQKH!#;y-H!#;y/I!#;y8pO2SKeO2SKfQ11QGzQG}f0frfTO2!#7DS73QKb!xl+aO!66o4KbQK^!sE4K_!s5&!5}n$HFQ!66e'K]O3SKgO3SKhQ7DQHFQK]!#7C-hQKa!#7C/r!$oTv!#Qc%!#R6+!#Ql$6flf5fk!#R6'!%]X4]!#R6%gOOf\Q21!$gs$!$oT9ufvQ2vfxO1!,]7-!,]'3fw!%;Y12!%;Y'!#Qs~!#Qs$!#4^$!#4|G!#5q5QHxQH!5o[-KiO2SK!0JL-!#5U&SKk!#5X8Q!&TqP!s>12N!#<8$l!#<K4m!s95n!#<^&n!#6#$oQ!66q:!sd$!$}`,!sA/!/x\$3QK]O4SKp!%tX6!#9ZNK`!$0]3!vI&!#<v2>Q!#<f0q!#9B3!#<f0oO2SK!1Qx2KWO2QK!1Qx3Ko!#<fAp!#<f'!1Qx/!s^$Ks!#<f>!%b$4!%ao=!ys3!14Q-KtO2SK!6}v/=pQHnO4SKvO4fUQKq!%aW4!#<M,7@QKZQKgO3QK`!'XV14@MQ1vQKjO2SKw!tS$!#;~1Q1uQ74QKt!'fZ$2SKxO2SKy!#QS1Ki!#<34!sa%f0!s`&O2Q!s]+!6GW3!t4&i!sR+SKz!#QV+!tm${Q4TQKig04B4SK|!}9-Q4UQHO!#<Y/p!#<Y$KFO1SK}!#<Y1p!#<Y/KGO3SK~!#<YEp!#<Y'pO!#<YDp!t9'!#<Y'p!#<Y&}Q2`!tj$!#<YIKFQK!3X7$1QKF!#<Y%QO4SL0QK~Q3_fq!#<\-q!yO$L!/;m&KeO2SL!#<b1e!#<D+fQKe!#<b-e!#<b/f!#<b'SL3!#<e%;PO2SL4!sF$KQ!#M22sO2fsf7fU!#M2DQ!u70L1QL2QL3Q!t%%9U!s_<4!#=M6!yZ&{!'mz$L!/1|$Kz!#=X5!$yq%vO2Q!sM6Kw!s5&!|K%!|-%3SL6g04C[!|>'!tN+L6QKz!#=T/sQH!0N&0!%nj-!%nY1Hj!~e973fo!#?l%!#HR0L7Q23Q!~Y;!#9N<!%8d7!%8^6!3>1,L8!#9E3L9!s95:!#9X%L!4m+$L;Q6g!#9X+!#O8-!sd$!&Oy/1P!&Oy-!t?$2O3Q>9O4SL<!#9]/!up%!#6QOKy!#665!vX$!#OU5>QKUO1SL!&j'+2SL>!#6Z3!#9e/L;O2SL?!#9e2qO2QL?!#9e2L;!#9e@!uf$O4O2SL@!#9e-!s^$L@O!'lBU!%Ic1HwO!#kE-;b!%tX-!&0l2eQ<M!#kE+!&o+%=!4wx3!%uo%!{<-!&0~0H!%+e$!{L;p!#M]&LA!{O2B!#km;!%I-&L!&53-@Q;!&[P'!%xh1HV!%xh'LD!%w#,VQ9~!$JP&LE!y0$VQL>!4~q$T!#<=;1vQKuO3QKy!#Qd0K=QKy!#fb$LFQ1!#fb5!5'Z$!#4W$Hy!#<A&LG!+&}%!#eu,LH!#<P174QKx!3%4$!#<X'KAQ!sN+!#fn3!sW%!t#5I!#<F+yO2SLJQ7?QKxO1!#]=4L!,bd,O2QLI!#]=5LJ!#]=&!sE/LF!s5&!#U6$Ky!#]8$LKQKP!s4$!#]3-LKQLI!#6@/t!#Lnv!#wW%!#Ln+!#w`$6fnf5fm!#Ln'h!&'L5!#Ln$iOOf^Q21f!-Ma=fwfxQ2vfzO1O3f\!#wu0\!%Vr6!,mD/fy!t8$x!#Lw~!#Lw3!|x5!|g6!}u7LGO2SL!3F$-SLMQ=\Q!|[=!#b:E!#:<->Q!'ss&!#9c&N!#9v4O!#9v&!3oP$LP!#b0/!%Jo-!sd$2O3QE`!#b0$LQ!#9Y0!v$-!u@%!s2&!#3<3!v-2L!7EW0!ur$!#9Y2>Q!#9Q0R!#3n3!#9Q0PO2SLS!#9Q1L>O2QLS!#9Q3P!#9QAQ!#9Q'T!#9Q/PO1QLT!#9QV!%U>2Ifq!#jt$LU!#9[0V!#77-!&202eQ;Q!#9[+!'}n%LV!%Z\3D!#8C+W!%Ut,!&2H0!$85$q!ss%SL!zt:73fq!#9k'Y!#9k1Z!#9k;!%U+%!#;v/;!$rh:!#83'xQLU!#K3,!#8@&!$\>0SL\!#<G2Hm!&38'L]!z;-v!#;++!y}$WQLR!'X<$U!#e4;LL!#e4$LH!#Oe2EDQLA!#e6/!#e-'1!'B_1>Q!8_j/L!7w1$3SL_O2SL`O2SLa!uw$!#;:24?Q1<Q!w/$K\O2SLbO2SLcO!&+M-=!sU4AO2SLd!wm+!#Ku&=QLeQLe!#9~6dQL`!#9~$!sE-La!s5&4ig04FlSLfQLA!#`%+L_O3SLgO3SLhg04GXQLAQL_!#:;-hQLe!#:;/u!#:;v!&$&8f6fof5f!-jA'!&#K6!#:;%!&#=$21f!-ir=fxfyQ2vf{O1O3f!-if0f!-ic6fz!#:;/z!t8$y!#:;~!#:;4!}H-!|5/!{|6!}@7!#A?$L!1S4%L!1d9-LjO2SLk!~_2l!|c9!#`?W!s/2>Q!|D$!|Q+!#`;4Ln!s95o!#:|&o!|~%pQ7KQLf!#`35!sd$!#`N8L!#`i&L_O4SLq!#`N5!#6s-!#6b1!#6H4Lc!#`N3!vX&!#;<2!s%$GcO1SLr!uM+2SLs!#4d3!#;D0pO2SLt!#;D2RO2QLt!#;D3p!#;DAq!#;D'u!#;D/pO1QLu!#;DD!%o}-!%ol1IB!&UC;!%nj=!#8{:I>!#8{5vO2SLw!#R$/!%md<!{l?v!#J,1SLxO2SLy!{i2zO4fXQLs!%d$3!#9N-LfQLYQLgO3QLc!#9N2IBQLcQLkO2SL{!tU$!#8d-g04JiSL|!uj&!#8@$!#=2'r!#XE+!#8~$!1\:$Q!tz%~O2SM0!#M24Lb!#M21!#Ex%|f0!#L\%Ly!s|&!se+!8'K%QLj!s]5!sz$!6b}$f0!s]3!#:Q-!sQ&!5tH%L!0[]$M1!#M{'!u{$M2Q4TQLjQK|Q!#42+g04KG!#4J$!#cC/s!#cC$;PO1SM3!#cC1s!#cC/L4O3SM4!#cCEs!#cC'sO!#cCDs!t9'!#cC'!4LH$<QM3Q2`!tj$!#cCI;PQ;P!sn&;P!#cC%TO4SM5QM4Q3_ft!#cC-t!zW$M6!$64/sO2SM7O2SM8!#cM/M!+%F%!$67'!sK%9QM7!#cX,M7!#cX-M9!#cX+M:!#y?/!+][$M;Q1!%U_[8n!$_fAmQ3I!%U_J8=Q1OQ7:!%U_1!#dE;3Q!vr0M6QM8QM:Q!uH%!#d~C!zo&cO2SM<Q7?QLb!#Ul3L|QM<QM!|X&1O3SM=eQM=!#BO'{!s<$!#BO%LoSM>!~i&3SM?g04M[!~y'!t$+M?QM1!#BA/vQ!&%D1!#7#A!#5J6L}O2SM@!#:F4!#559!#diB!#=x4!s%$!7HC5MA!s95B!#=\%MBO2O3SMCQ6gQM>!#=A5!sd$2O3Q6hQ6iO4SMD!#=D5!v/PM0!u|;!#=D2>Q!#=</ME!%uT@MCO2SM!'K~2LsO2QM!'K~3MC!#=<@!u^$O4O2SM!'K~/!s^$M!'K~E!&#;-!&#&1IR!#=<<!%~$<!#=<;N!#=<4MHO2SMI!#=</!%v}<!t18!#=<$MH!#=<2MJO!#P</MKO4SMLO4fYQME!&#'<4iQM>QM@QLyO3QM0!$5r1TQM0QLwO2SMMQ!#=:2Q1eQ!#=8:s!#=80!t}%MJO2SMNQMH!v,%O!#=:&SMP!t@&!t#,~!#3r&!tL$!&''$MRQ!sP8L!+U[$MSQM!#9=$=QMS!#Ou'MSQMSO3eQMRQ6\QLvQL~!#3a$!si'!t8%!{i$!t8'TQ6EQL~!s6%!#44'T!sp&!s5&M!s5&!'Ct$!vI%3SMUQ6_!vW'!sb,UQM!+T=0w!#P3v!&Gv8f6fqf5fp!#P3'!&G65!#P3%!&G4$21f!-|r=fzf{Q2vf}O1O3f_!#P30_!#P36|!#P3/|!t8${!#P3~!#P33!~^H!}%7MNO2SMV!#G#0MWQ23Q!|o;!#vaQ!s8/!s>->3!#8l-X!#9#4!&023SM!&/z&M!&/z$M[Q!7ZR-!#vf-MY!#Op;M!&/z&>9O4SM\!#9R/!up%!#5tOMO!#5I1MKO!&4N$Gf!#4I3!#930[O2SM]!#931MEO2QM]!#933[!#93A\!#93'^!#93/[O1QM^!#cgW!$b`3!4fJ%M_O!#cg-HI!#8:/!&B31eQ<i!#cg+;b!vE%!0uz3!&9-%!zs-!#w`0I!#vD=!#7N:t!#7N6!#t42xQM_!#:l5`!#9{3aO2SM!%W=K!&#\%!&=m/=h!#wF'!&=R0II!&=R&!#;n,V!#<y;Ma!tT2O4fZQGffYQ23fX!#;P864QMVQMIO3QMO!'$T0M!8pF';!#LU$SMcg04ODfsQ7pQIN!v&&OQ1WQIN!2063fu!y-&!6Dl%MeO!%;<3M_!sk%!+~C'MdQ!+~C-!sb&O2QMeO!%;+/!s@&!+~C2I!2/T%MfO2SMgQ2hQM!6E=$O!%;#,!sL&!2/w4fw!u&&h!sm&i!uX%MiQ!%;%2!sI&!2/^1fx!sg&j!v<&!%:s/!s<'!+~Z-H!#Tw%H}O!%:[0!s?&SMkeQMk!0%N/!%8|1!0G2/zO3O3SMl!sE-R!s/&C`!6Bt4z!%6w/9p!%9//^!sV&!%8R'O!07F,Ml!08$6!08T,!070F!,$b\!06aD!6wOG!06aO!,%ED!$a&D!%2?9E6!,t'EP!ujCKJ!$ahA!8VD,51!,&o'O!4_p\^SMm!zZ0!00a-KL!~++f4!00a1!$b'$2!#W#&f4!,'1$!,t>,f7Q1Of4!-#5&!~E&s!%/p+!u8$!%,UD!%,C1!$bZ%Mn!$<N0{!%,C$I4!}E%74!s1'f{f5f6f?fHf]O!6k]$!0/g'sfz!t[%z!t[&!%,?G!s8$k!wD$!#GO%cQMOO!+/b3tO1O!'0Q,y!#Gcv!4_3%!#Gc+!#q%$6fsf5fr!#Gc'!&BI4!/NE%fnOOfcQ21f!/<Y=f|f}!$}#%@O1O3f!/N30f!/N06f~!#Gf/~!t;$}!$|v~!$|vNIs!#<j0dO!#A2/V!#=d-I!$8P4k!#A2,V!#>:$!1{E3!#>j&!#A2'!$#A1!&H`%!#>J7!#A2:u!#A2Id!#A23!#:m%!#A/+o!sn&!#A+Fk!#D<4=p!#A+'!#C|0Il!#C|+!#A+'m!'C1,!#A+1oO!#A+3[QGf!'P1$Y!zM-!'1T%g04Q8ftQ7p!#?d'!#>|$M_!#@Q$Mg!#@43!#?R&!#@4&Ik!#@4/!#?5%O2QMf!#@40!#?O'!#@4,M!%TK%Mi!#?~3!#?:'!#?~0!#>u%SMp!#?t%p!#?t4!#?@3{!#?@'!#?j0!s<'!#?j-I:!s:%I:!#?j1!s?&SMqeQMqQMmQ!#652|!#65$J\!#65'!s1&f|f5f6f@fIf^!#654!%Z7'!#65U!#4s&!~g$tO1Q3y!#3D$!t+&!+DK45Q4@!#PE2r!#6`,O!s2&Q1JQ77O1SMs!x=$1O!%WT&!sQ+!$=O+!tW2u!tW4!t1%u!t1-uO1Q!t%6u!t%3!&Sd'!&OU4!&Mv-!&Me1!&MH:!~k;v!~kIIk!~kEt!~kD!&N8=!tz/2;!'%U%!#SD-!#5q&!&N&4!~q9t!~q5\QGf!&N+5!%2A-w!x/:x!x/-x!x/9x!x/5!sj1y!sj-y!sj9y!sj1!&z2'!&uo$!vi/!s+5!&'9'I;!#9|,!%jP3!sJ&7O2Q!'@]$!%jJ25D!%jJ+!yo+!&V;&I9!#9dRz!ywJ:!ywEuO!#9dK!&'9&J!4aR'd!#S`,!z,4z!z,3!4mY+!sd%iQ=yQIG!%mV/s!&hn,!z;2u!z;5`QGf!&vP$^!z;3!y:-{!y:-{!y:9|!y:24!'gu32;!58+$SMvO2SM!$b[/!sN2~!sN%xO2SMy!$9-1MwO!'gs<Mv!'gs%Mz!'gs%Mv!#ft-zQ!tF$!#ft'p!1l9$!%DMwD!%DR1!#FF'p!'&W'6f|f5f{!#FI'v!%DR5!#FI$wOOflQ21fkQ!%DP?Fp!3e&$!t3$IO1O3fj!#FO0j!%DP9H!%DP2H!%DP&G!#g@~!#g@9!s+5!4l:2If~!#Wv%!87&+Q5;Q=|O!%BI,!&8v2eQ=!'aA,IlO4O4SM|Q!4z/2D!%C`&SM}!%DV,!&960J!#_a%!$lG9!#4&:~!#FhI{!#4&CN0!#4&L=u!%Gc4J!3rd3Mx!#:}/!%Ga0=l!%Ga+!%F0'i!%Fn/!uv/!tl%!tj-SN1O4fdQGf!&iu$b!#kh'!'iC:!w`/!wO2!w<5My!v$4!t?&HM!t?2O7Q!'hb[!5+S2I!~-$!zJ%N2!zJ1i!vc/!5&~4=J!zJ-s!w9%!,sM3!x#'!us,!%Ld0J!$N<%!'hOB={!|&5J!2HO?@!y{%3!y%0!|71=t!%Lq'!y%,q!yo6!s~%!{L5N2!{LCO!#:S3eQHMfdQ23fc!#ga6!#8j:x!'iJ%My!#gt1y!}R'!#:k&!5JO$2SN4Q!'iI$!s:%Q!'fX%!&@%j!#^N@>Q11QMrO2SN5!%B\0N6!#_1LMsO2SN7!$4++!%Btb!%i?,SN8!tWE!'g%S!#?_&f0O2SN9!%^Q$!#?X&!$8V%f!zW$:!&QI$!'g64f0!{$,!&4S$2!'gC0N4QMyO!'gC6!{`-O!3nA0E!#>fyFp!%Zx&!#>p$!#>f/!&PB-6f~f5f}!#>l'!5>g4o!#>l%yOOfnQ21fm!#>l@!4pA$!#>l%KO1O3fl!#>l0l!#>l9!/_121!/_1&1I!#>l~!#>l+SN;!#7QEz!#7Q5!+\$$SN!2580=q!#53-!#?S'=LO2QIj!#:\$=Q!58V2D!#6T&SN>!#7G+!#?[1!&/-$SN?!#7JEg!#9&4!58F:!zh%A!#JB1SN@!#9:2=`!#9:&SNA!#7M,]!#8M;!#7M5<!#7MQSNBO4ffQHMfeQ23fd!#^,4!&=u2EQN;!u/0!w7/!v~2N?!u09!}{/!v9&SN!'>s1NDQ23Q!tn;!'=05N!'=0,!v}/!vl5!'=0,NEffQIL!ut4Q!'<L[!5Fb1=[!{#1!53;%=eO!52],!5D%-!#?f1!&5q$!veEB!ve'!+/S1N!%Mc,=w!57B,!5@j,>0!z}$!$cD+gQIL!'an$e!#=Q5!&=W8!y-$!vm9QI[Q!'7P'!sI$!'7P-N!'7P%NH!'$s7NI!wc6bQIcQ!'6+:!uiM!%fA,gf0!uh;!'6+&NHQIfQ!'5]3NIQ@y!sC$!'5]@NHQ!'5]4NF!'5]H!xR$!,pN$!'5Z2!#8l$!#;<x!4k#2!#;</!#;Y,!0O`$!/i'$1!/i''!'_l%!5S30!#;B$}OOfrQ21fq!#;B@Lp!1ib$!t?$OO1O3fp!#;B0p!#;B9!/hS21!/hS&1M!#rb~!#rbN!~3+J!2PC%NJ!#;P5E!%pn5tO4Q!5AP'!5C01>!$5]$=qO4O4Q?!'5b4^!5C,$!#3x+!#<n0J~!#3xHE!#3x&!5AiJxQ=l!#5L/ZQ!5P]3Q>!2oX-Q?V!vO:!3^H%NL!5Bh'!#82+`Q=g!~9/jQIu!&kM$h!#:}0!'59B!u]$C!}'-SNM!'%5$!'4nP!sn$F!#Ne$N!vR%O!#G^$P!'4kF!w#$2?O2SNQ!'4k-NOQJ2f0QNNQ4TQNNQ!'4E$!t=+!'4L4p!%z/$Q!3DB-FO2SNRO1SN!1m5'!$]i$!sS+!#?8'!$Z2$N!%`o$NT!3DBHHO!3DB,HO1O!3DBEH!tM-!$^$&!se'2O<QNSQ2`QNRO!$^'JNRQNR!sq&!u6$<O<fhO4SNUQNT!1F2%IO!3DN0!592$NV!$^1%=WO2SNW!$^#%=X!#lg&X!sC,XQ=!:1t-=W!$]w-NX!$]w+NY!$]w-!t;%!s>$ZQ11Q!'2o?!u$3NVQNWQNYQ!sb$!%mo\!#Pw8N6!',/0N!'#~QNQN9f1O2QN:!$/u3!9xW%!zn%K!#i#%!s5,f>O!&z,,!'3n;N[!|@/NN!|8&\!'3n6!t&%!y\$SN]!'3u&N^Q2hQ!s6$O2f^!sR0!xr&_QEofl!&S,%!s@0`!&S7+!s>+Q!&S>8!sF%J!&p|+!s6'O2SNaO!&SW&!s=-!#~J+SNb!&Sa%!s\0c!$eG%!s;-!z:&!&Sr'!vn+O2SNd!#~x$Nd!s=/O!#TD%SNe!&T'%!sZ0fQ2h!wk-!&>]-!s;$LO1!t90L!s]%!1>}%Ng!$#Q/SNh!&TM%!sS0i!va0L!va&!s;&!vL/M!uY%!3I0+Nj!&T[%!sF-SNk!sv0M!sv2!tN-N!sv%!&Tf'SNl!t>0!sF$SNm!s^3O!s>%n!5wK5!&Q86g04ReSN!$A$$s!sO$!#gE+pO2Q!&SL%!sG%!1ad'Q!&T&'!$AY,2q!7ZC1!&Qi2>Q1!'b7$2SNq!$A;'O!&RT,Q!7b'&2|O2SNr!u&&!s/+!+FN8J!$S?05!$SK0!+sj82SNs!sl&!ut$g04S!75-$6g04S!t3$NpQ16!v5'WO2O4O3O2SNt!&TZ1!sl%!su'8^Q!1U7$!sE1!v,'2x!$EA'!sE8z!vr4x!vr,x!uo0MrO!&U-1!ss5!1Vj&O!$EG+!vj39o!+IU6O!&U_iC!%}`+!&T]]!sl-BH!&T]x!$Ft$!&W;+Nu!#cs_!$Gk%!&T`+MO!8C&~!'=U,Nv!u/D!1i}Bu!sx0!&TctCbO6SNw!s{,!&+l?!&Tf38{Q3D!&TfS!#ijD!7bd+Nx!suD!y&V!#kP$!4GV,!yWCIQ!#kB,SNy!tc+4^O!1Ux^!1Ul93ZQ!&T@'CdQC!'My%Q2h!6tf$2SN!0@K$hf4!&R_&!sI+!8=t&N{Q1Nf8Q2hf6!1iQ$!sI&1GQ11!&TU$!$L<+SN|!#?u1!s\%!&S^/!&U4$!$2_+!#lQ&7O2Q1Of7!#lN%SN}!#?K'!sB,!'/h1!s+G!$M-7!s+$_f0!'0i'1WO2f!#=a&QO1!&SH/CfD!6,b&i3w1rpB213w!s+$ip!$=c?!#N|%3!,>T$!#>l$!'1#2NaO2!'0|/N`QNbQNcQNeQNfQNhQNiQNjQNkQNlQ!#>e$Nn!sr$!68E+1!%{_'!7\X&!t2-!#p2$~f1!#JV&Jm!#JN&!2M/+!%{b+!s[&2O!1zRO!#:k-sO2SO0!#:a&t!#?Z/8K!#?Z$2qO3S!$Xw&!#>GO!s%$G<!#>J71O2!#=R+!#;Z'8fO3SO2!#<F9!s?%O3S!#<E;!sQ%!uH5!t8&d!uH/!5Sm$!sq6O1!s734!#=>@!'P-$BD!1|,w91Q3Q!'43<;3!'3aJ!#={C!#7S@G!&lu/!#:;[!#=xg!3cb+!8]6$!tZ[!#=KC92!v4E!#=Kh!#=/_8u!1owR9!7|eC!#;?,!t_@!'9e$4`!tI+!#;i]!1}zYQ!'8b+f2O2!'9n$Nf5!':+&Cd!#;N+!&}'+!#<E,6O2f9!#;z'!#<;$;Q2hf7!#<;/!#;}67O2f8!#;}0!8Q9-N!-n$&9AQ3!tJ+!#;Y]!1~\BW!/X%,W!s0%!8T|/!u~$1f4O3f3f4!#<7%SO1f1f2f5f7f8f9fEfFO?!#<7&x2z!#;~$xp!$Ru+!#<DH!&Vv$IO1f@O6fbf]fhf`f_O!7vw$!'<&HNM!&SL$!#e<:NP!&Th0!#de/NQ!&Th-NOQJo!#dR$!#[o,N\!&TU-N^Q!&YK$N]!'0=%!#pe&M!#pey!2>X2!#pe/!2>a-6p+01!0KM$1!0KM-!+Qj,!#ps/3!#oJ&BOOfvQ21fu!#pn@Pp!1lG$!tH$SO1O3ft!#pn0t!#pn9R!#pn2!0J{&1Q!#pn~!#pnW=!3G;5!w%%I!#pk4>FO4Q?R!sj4u!sj5>!$eL$=t!#nk$!63q3?VQ=z!#py-!#r?1!&s4'I!tR'!#os0!sL%N!%$f+!#pqA?EQ=ZO4Q?`!u43>1!u4%!638+!#q#'e!#q#/!+#_9={!sf%>IQ=!2uz/NLQ=x!#p|-nQFa!$4@$l!#p|/!&WXw!'jq$!&|bK!#P}-!'jARJTQJm!'j0BNaf1f<!'my+!#5KF!&deJ!$SE%N3!&dF6i3y2Q1!sw$yi3z2SB!s2$z!/f@'!&f`5!/c>&!'Lk>!t+$!/^R,MbQM`O2!/YH@!s-I!s+$!&fIA!v::!sJ%!v:$!ti,4!+E\$!ti6!,uHA!t3:j!t3'!s4$ci3{5TAILI!s5${i3|2WM!s2$|i3}2M!%ND$}i3~3AC!&iA$~i403RECpB214!%OK$!8&o$f!s+$g!s+$h!s+$!+\h$j!s+$k!s+$l!s+$!:tw~!:twupB0!3iT'f0!$8Q%Vi413RN!t?$41o").
Qed.

Lemma max_cached_range : forall c, 1 <= c <= 31 -> 2 <= max_cached c <= 16 /\ max_cached c mod 2 = 0.
Proof.
  intros c Hc. unfold max_cached.
  assert (E : c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7 \/ c = 8 \/ c = 9 \/ c = 10 \/ c = 11 \/ c = 12 \/ c = 13 \/ c = 14 \/ c = 15 \/ c = 16
              \/ c = 17 \/ c = 18 \/ c = 19 \/ c = 20 \/ c = 21 \/ c = 22 \/ c = 23 \/ c = 24 \/ c = 25 \/ c = 26 \/ c = 27 \/ c = 28 \/ c = 29 \/ c = 30 \/ c = 31) by lia.
  repeat (destruct E as [->|E]; [zfact|]). subst; zfact.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition KKref {R} (k : astate -> bool -> AM R) (c n : Z) (st2 : astate) : AM R :=
  k (put_cls c (cls_set_count (n - 1) (cls_set_num_freed (c_num_freed (get_cls st2 c) - n) (get_cls st2 c))) st2) true.

(* [comment removed for export] *)
Definition refill_tail_ret (L : alayout) (RNG : footprint) (sp : word) (st1 : astate) (c lo : Z) (fl chunks0 : list word) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let r := get_cls st1 c in let S := size_of_class c in let n := max_cached c / 2 in let CHK := acache_addr L c + 16 in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  fp_le RNG RNG' /\
  exists mu' mfa' ncnt sj' (stm' stn' : word),
  let nf2 := nf + ncnt in let au2 := au + ncnt * S in
     (   mu' = mu
      \/ (nf < n /\ (mu < au + (n - nf) * S /\ mu' + 64 <= UWIN) /\ mu' = mu + rup (au + (n - nf) * S - mu) K_USER_MAP   (* [comment removed for export] *)
          /\ rw_cells asegs m' (RB + mu) [CB (Z.to_nat (mu' - mu)) (repeat (Z_to_bv 8 0) (Z.to_nat (mu' - mu)))]
          /\ fill_at m' (shad (RB + mu)) (shlen (mu' - mu)) 0xfa
          /\ rng RNG' (RB + mu) (mu' - mu) /\ rng RNG' (shad (RB + mu)) (shlen (mu' - mu)) /\ fp_bw RNG'))
  /\ mu <= mu' <= K_FREEARR_OFF /\ mu' mod K_USER_MAP = 0
  /\ ((n <= nf /\ ncnt = 0) \/ (nf < n /\ ncnt = (mu' - au) / S)) /\ 0 <= ncnt /\ au2 <= mu'
  /\ (   mfa' = mfa
      \/ (mfa < 4 * nf2 /\ mfa' = rup (4 * nf2) K_FREEARR_MAP
          /\ fill_at m' (shad (FA + mfa)) (shlen (mfa' - mfa)) 0xfa
          /\ rng RNG' (FA + mfa) (mfa' - mfa) /\ rng RNG' (shad (FA + mfa)) (shlen (mfa' - mfa)) /\ fp_bw RNG'))
  /\ 4 * nf2 <= mfa' <= K_FREEARR_MAX /\ mfa <= mfa' /\ mfa' mod K_FREEARR_MAP = 0
  /\ n <= nf2
  /\ u32arr asegs m' FA (fl ++ fvals au S (Z.to_nat ncnt))
  /\ junk_at m' (FA + 4 * nf2) (mfa' - 4 * nf2)
  /\ get_cls st2 c = mkAClass mu' au2 nf2 mfa' (c_count r)
  /\ (st2 = st1 \/ st2 = put_cls c (get_cls st2 c) st1)
  /\ munch [(bv_unsigned sp - REFILL_STACK, bv_unsigned sp);
            (RB + mu, RB + mu'); (shad (RB + mu), shad (RB + mu) + shlen (mu' - mu));
            (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
            (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
            (RI, RI + 8); (RI + 16, RI + 56); (RI + 68, RI + 69); (RI + 72, RI + 80);
            (acache_addr L c, acache_addr L c + 4); (CHK, CHK + 4 * n)]%Z m m'
  /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
  /\ rw_cells asegs m' RI [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m' (RI + 16)
       [C8 (Z_to_bv 64 (nf2 - n)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 au2); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu'); C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m' (RI + 68) [C1 (Z_to_bv 8 0)]
  /\ rw_cells asegs m' (RI + 72) [C8 stn']
  /\ u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ rw_cells asegs m' (al_t L + 2792) [C8 stm']
  /\ rw_cells asegs m' (acache_addr L c) [C4 (Z_to_bv 64 n); C4 (Z_to_bv 64 (max_cached c)); C8 (Z_to_bv 64 S)]
  /\ u32arr asegs m' CHK (skipn (Z.to_nat (nf2 - n)) (fl ++ fvals au S (Z.to_nat ncnt)) ++ skipn (Z.to_nat n) chunks0)
  /\ azero m' (shad (RB + mu')) (shlen (K_FREEARR_OFF - mu'))
  /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ m3_cells L m'.

Lemma refill_tail_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (rav sp gp tp t0 t1 t2 s0v s1v a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (rax a1x a3x : word)
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st1 : astate) (c lo cntc : Z) (sj fl chunks0 : list word) (stm stn : word) (fj fr0 : list byte),
  let r := get_cls st1 c in let S := size_of_class c in let n := max_cached c / 2 in let CHK := acache_addr L c + 16 in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk asegs m lo (bv_unsigned sp + -32) -> ATOP <= lo -> lo <= bv_unsigned sp - REFILL_STACK ->
  mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
  rw_cells asegs m (bv_unsigned sp + -32) [CB 8 fr0; C8 s1v; C8 s0v; C8 rav] ->
  m3_cells L m ->
  rw_cells asegs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (RI + 72) [C8 stn] ->
  u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells asegs m (al_t L + 2792) [C8 stm] ->
  u32arr asegs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells asegs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  rw_cells asegs m (acache_addr L c) [C4 (Z_to_bv 64 cntc); C4 (Z_to_bv 64 (max_cached c)); C8 (Z_to_bv 64 S)] ->
  u32arr asegs m CHK chunks0 -> length chunks0 = 16%nat ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  (* [comment removed for export] *)
  a_space_beg st1 = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  rng RNG FA mfa ->
  AIMG_HI <= al_ctx L ->      (* [comment removed for export] *)
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      refill_tail_ret L RNG sp st1 c lo fl chunks0 m st2 RNG' m' ->
      implS asegs RNG' (aembed ATOP (KKref k c n st2)) (epostF Q)
            (MS (mkR rav sp gp tp t0' t1' t2' s0v s1v (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc rav) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG (fun ms' => implS asegs RNG (aembed ATOP (gfa_tree st1 c n k (KKref k c n))) (epostF Q) ms')
    (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 (acache_addr L c)) s1v
             (Z_to_bv 64 (al_t L + 208)) (Z_to_bv 64 (max_cached c)) (Z_to_bv 64 AINSTANCE) a3x (Z_to_bv 64 c) a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x41ff8) fc None m (seg_rom asegs)).
Proof.
  intros until fr0. cbv zeta.
  intros ST CEIL LO MI TP FR MC MTX REG EXH STN STATS LSJ STM FL LFL FL31 FJ REC CH LCH AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFA CXI TIC KONT. band_lin.   (* [comment removed for export] *)
  pose proof T0 as TB. unfold sclr, KLS in TB.   (* [comment removed for export] *)
  unfold AIMG_HI, AINSTANCE, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR. box TCX. box SCX. box TSP.
  pose proof (max_cached_range c ltac:(clear -HC; lia)) as [MCR MCE].
  set (n := max_cached c / 2) in *.
  assert (N : 1 <= n <= 8 /\ 2 * n = max_cached c) by (subst n; clear -MCR MCE; Z.div_mod_to_equations; lia). destruct N as [N N2].
  assert (ACE : acache_addr L c = al_t L + 208 + c * 80) by reflexivity.
  pose proof (munch_refl [(bv_unsigned sp - REFILL_STACK, bv_unsigned sp)]%Z m) as MUN. pose proof (wmono_refl asegs m) as WM.
  zstep.                                                       (* [comment removed for export] *)
  setreg 9 (Z_to_bv 64 n) ltac:(subst n; f_equal; unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 32) with 4294967296;
                                replace (Z.of_N (32-1)) with 31 by reflexivity; change (2^31) with 2147483648;
                                rewrite Z.shiftr_div_pow2 by (clear; lia); change (2^1) with 2; clear -MCR; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep.                                         (* [comment removed for export] *)
  setreg 11 (Z_to_bv 64 (al_t L + 2768)) ltac:(f_equal; clear; lia).
  step. step. step.                                            (* [comment removed for export] *)
  step.                                                        (* [comment removed for export] *)
  apply evtF_done. name_sp sp (-32).
  eapply getfrom_spec with (lo := lo) (L := L);
  try lazymatch goal with
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- AIMG_HI <= al_ctx _ => assumption   (* [comment removed for export] *)
       | |- implS _ _ _ _ _ => idtac
       | |- stk _ _ _ _ => rewrite Hsp; exact ST
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- _ <= bv_unsigned _ - _ => rewrite Hsp; clear -LO; lia
       | |- mem_inv _ _ => assumption
       | |- m3_cells _ _ => exact MC
       | |- rw_cells _ _ (aregion_info _ _) _ => exact MTX
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => exact EXH
       | |- rw_cells _ _ (aregion_info _ _ + 72) _ => exact STN
       | |- rw_cells _ _ (afreearr _ _ + _) _ => exact FJ
       | |- rw_cells _ _ (al_t _ + 2792) _ => exact STM
       | |- u64arr _ _ _ _ => exact STATS
       | |- u32arr _ _ (afreearr _ _) _ => exact FL
       | |- u32arr _ _ _ _ => exact CH
       | |- Forall _ _ => exact FL31
       | |- length _ = _ => first [exact LSJ | exact LFL | exact LCH]
       | |- azero _ (shad (aregion _ _ + _)) _ => exact AZU
       | |- azero _ (shad (afreearr _ _ + _)) _ => exact AZF
       | |- a_space_beg _ = _ => exact SBE
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => rewrite Hsp; eapply rng_sub'; [exact RSTK|]; clear -LO SPR CEIL; lia
       | |- rng _ (aregion_info _ _) _ => exact RRI
       | |- rng _ (afreearr _ _) _ => exact RFA
       | |- rng _ (al_ctx _) _ => exact RCTX
       | |- rng _ (al_t _) _ => exact RT
       | |- @eq word _ _ => first [reflexivity | exact TP | rewrite ACE; f_equal; clear; lia]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       end.
  all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
            clear KONT; rewrite ?ACE; first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM N HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC TB CXI; lia]).
  (* [comment removed for export] *)
  intros st2 RNG' m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' GR.
  unfold getfrom_ret, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP in GR. cbv zeta in GR.
  destruct GR as (FPLE & mu' & mfa' & ncnt & sj' & stm' & stn' & UD & MUB & MUM' & NCE & NC0 & NCS & FD & NEWB & NEWM & NEWMOD & NLE & AR & JR & GC2 & ST2E
                  & MU2 & WM2 & MI2 & ST2 & MTX2 & REG2 & EXH2 & STN2 & STATS2 & LSJ2 & STM2 & CH2 & AZU2 & AZF2 & MC2).
  box UD. box FD. box NCE. box ST2E. unname_sp.
  apply (rng_fp_le _ _ _ _ FPLE) in RIMG. apply (rng_fp_le _ _ _ _ FPLE) in RSTK. apply (rng_fp_le _ _ _ _ FPLE) in RT.
  assert (SHF : shad (afreearr L c + c_mapped_free_array (get_cls st1 c)) + shlen (mfa' - c_mapped_free_array (get_cls st1 c)) <= 0x10007fff8000
                /\ shad (aregion L c + c_mapped_user (get_cls st1 c)) + shlen (mu' - c_mapped_user (get_cls st1 c)) <= 0x10007fff8000
                /\ 0x2008fff7000 <= shad (afreearr L c + c_mapped_free_array (get_cls st1 c))
                /\ 0x2008fff7000 <= shad (aregion L c + c_mapped_user (get_cls st1 c))).   (* [comment removed for export] *)
  { unfold afreearr, aregion, K_REGION, K_FREEARR_OFF. change (2^32) with 4294967296. rewrite !shad_div, !shlen_div. unfold ASHOFF.
    clear -SP1 SP2 HC MU MUB MFA NF NEWB NEWM. Z.div_mod_to_equations. lia. }
  destruct SHF as (SHF1 & SHF2 & SHF3 & SHF4).
  assert (GEO : aregion_info L c = al_space_beg L + 137438953472 + c * 128 /\ aregion L c = al_space_beg L + c * 4294967296 /\ afreearr L c = al_space_beg L + c * 4294967296 + 3758096384).
  { unfold aregion_info, afreearr, aregion, K_REGION, K_FREEARR_OFF, K_SPACE_SIZE, ARI_STRIDE. change (2^32) with 4294967296. change (2^37) with 137438953472. repeat split; reflexivity. }
  destruct GEO as (RIE & RBE & FAE).
  xport FR MU2 WM2 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE RBE FAE ACE T0 T1 MU MUB NF MFA NEWB NEWM SHF1 SHF2 N Y TIC TB SHF3 SHF4; lia).
  xport REC MU2 WM2 ltac:(ub TSP; clear -SPR CEIL LO SP1 SP2 HC RIE RBE FAE ACE T0 T1 MU MUB NF MFA NEWB NEWM SHF1 SHF2 N Y TIC TB SHF3 SHF4; lia).
  clear ST MI MC MTX REG EXH STN STATS STM FL FJ CH AZU AZF.
  replace (ret_pc (Z_to_bv 64 270360)) with (Z_to_bv 64 270360 : word) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  iprefix.
  step. if_lit.                                                (* [comment removed for export] *)
  snapshot [(acache_addr L c, acache_addr L c + 4)]%Z MUc WMc.
  box MTX2. box REG2. box EXH2. box STN2. box CH2. box STATS2. box STM2. box AR. box MU2. clear MUN WM.
  step.                                                        (* [comment removed for export] *)
  unbox MU2.
  carry AR MUc WMc ltac:(rewrite length_app, fvals_length, LFL, FAE, ACE; ub TSP; clear -SP1 SP2 HC T0 T1 NF NC0 NEWB Y TIC TB; lia).
  carry MTX2 MUc WMc ltac:(ub TSP; clear -SP1 SP2 HC RIE ACE T0 T1 Y TIC TB; lia).
  carry REG2 MUc WMc ltac:(ub TSP; clear -SP1 SP2 HC RIE ACE T0 T1 Y TIC TB; lia).
  carry EXH2 MUc WMc ltac:(ub TSP; clear -SP1 SP2 HC RIE ACE T0 T1 Y TIC TB; lia).
  carry STN2 MUc WMc ltac:(ub TSP; clear -SP1 SP2 HC RIE ACE T0 T1 Y TIC TB; lia).
  carry CH2 MUc WMc ltac:(rewrite length_app, !length_skipn, length_app, fvals_length, LFL, LCH, ACE; clear -HC NC0 N NLE NF; lia).
  carry STATS2 MUc WMc ltac:(rewrite LSJ2, ACE; clear -HC; lia).
  carry STM2 MUc WMc ltac:(rewrite ACE; clear -HC; lia).
  lazymatch goal with |- evtF _ _ ?P _ => remember P as PP eqn:HPP end.
  refresh RSTK. do 5 step.                                            (* [comment removed for export] *)
  lazymatch goal with FRM : rw_cells asegs ?mm (bv_unsigned sp + -32) _, STK : stk asegs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp) end.
  subst PP. apply evtF_done. eapply KONT.
  unfold refill_tail_ret, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP. cbv zeta. fold n.
  split; [exact FPLE|]. exists mu', mfa', ncnt, sj', stm', stn'.
  split. { with_box UD ltac:(destruct DX as [Emu|(LT1 & LT & Emu & ZN & FI & G1 & G2 & BW)];
           [ left; exact Emu
           | right; split; [exact LT1|]; split; [exact LT|]; split; [exact Emu|]; split; [| split; [| split; [exact G1| split; [exact G2| exact BW]]]];
             [ eapply cells_frame; [exact ZN | exact MUc | exact WMc |]; cbn [disjoint_from cells_size csize Nat.add]; rewrite ?Z2Nat.id by (clear -MUB; lia)
             | eapply fill_frame; [exact FI | exact MUc | exact WMc |]; intros _; cbn [disjoint_from] ];
             ub TSP; rewrite RBE, ACE in *; clear -SPR CEIL LO SP1 SP2 HC T0 T1 MU MUB SHF2 Y TIC TB SHF3 SHF4; rewrite ?shad_div, ?shlen_div in *; unfold ASHOFF in *; Z.div_mod_to_equations; lia ]). }
  split; [exact MUB|]. split; [exact MUM'|]. split; [unboxed NCE|]. split; [exact NC0|]. split; [exact NCS|].
  split. { with_box FD ltac:(destruct DX as [Emfa|(LT & Emfa & FI & G1 & G2 & BW)];
           [ left; exact Emfa
           | right; split; [exact LT|]; split; [exact Emfa|]; split; [| split; [exact G1| split; [exact G2| exact BW]]];
             eapply fill_frame; [exact FI | exact MUc | exact WMc |]; intros _; cbn [disjoint_from];
             ub TSP; rewrite FAE, ACE in *; clear -SPR CEIL LO SP1 SP2 HC T0 T1 MFA NF NEWB NEWM SHF1 Y TIC TB; rewrite ?shad_div, ?shlen_div in *; unfold ASHOFF in *; Z.div_mod_to_equations; lia ]). }
  split; [exact NEWB|]. split; [exact NEWM|]. split; [exact NEWMOD|]. split; [exact NLE|].
  split; [exact AR|].
  split. { eapply junk_frame; [exact JR | exact MUc | exact WMc |]. intros _; cbn [disjoint_from]. rewrite FAE, ACE. ub TSP; clear -SP1 SP2 HC T0 T1 NF NC0 MFA NEWB NEWM Y TIC TB; lia. }
  split; [exact GC2|]. split; [unboxed ST2E|].
  split. { eapply munch_trans; [eapply munch_weaken; [| exact MU2] | eapply munch_weaken; [| exact MUc]]; unfold sub_fp; cbn [outside]; clear; intros x Hx; lia. }
  split; [exact WM2|]. split; [assumption|]. split; [assumption|].
  split; [exact MTX2|]. split; [exact REG2|]. split; [exact EXH2|]. split; [exact STN2|]. split; [exact STATS2|]. split; [exact LSJ2|]. split; [exact STM2|].
  split; [assumption|]. split; [exact CH2|].
  split. { eapply azero_frame; [exact AZU2 | exact MUc | exact WMc |]. intros _; cbn [disjoint_from]. rewrite RBE, ACE. rewrite shad_div, shlen_div. unfold ASHOFF.
           ub TSP; clear -SP1 SP2 HC T0 T1 MU MUB Y TIC TB; Z.div_mod_to_equations; lia. }
  split. { eapply azero_frame; [exact AZF2 | exact MUc | exact WMc |]. intros _; cbn [disjoint_from]. rewrite FAE, ACE. rewrite shad_div, shlen_div. unfold ASHOFF.
           ub TSP; clear -SP1 SP2 HC T0 T1 MFA NF NEWB NEWM Y TIC TB; Z.div_mod_to_equations; lia. }
  eapply m3_cells_frame; [exact MC2 | exact MUc | exact WMc |]. ub TCX. unfold AIMG_HI, AIMG_LO.
  apply Forall_cons; [cbn [fst snd]; rewrite ACE; clear -CX0 CX1 T0 T1 TIC HC Y TB CXI; with_band CX0 ltac:(lia) | apply Forall_nil].   (* [comment removed for export] *)
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition refill_ret (L : alayout) (RNG : footprint) (sp : word) (st : astate) (c lo : Z) (fl chunks0 : list word) (cnt : Z -> Z) (m : amem)
    (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  exists m1, munch ((bv_unsigned sp - REFILL_STACK, bv_unsigned sp) :: ic_W L 1 31)%Z m m1 /\ wmono asegs m m1
  /\ refill_tail_ret L RNG sp (init_cache st) c lo fl chunks0 m1 st2 RNG' m'
  /\ (forall j, 1 <= j <= 31 -> j <> c -> arec_hdr L m' j (cnt j) (max_cached j) (size_of_class j)).

Lemma init_cache_cinit : forall st, a_cinit (init_cache st) = true.
Proof. intros st. unfold init_cache. destruct (a_cinit st) eqn:E; [exact E| reflexivity]. Qed.
Lemma init_cache_cls : forall st c, get_cls (init_cache st) c = get_cls st c.
Proof. intros st c. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.
Lemma init_cache_space : forall st, a_space_beg (init_cache st) = a_space_beg st.
Proof. intros st. unfold init_cache. destruct (a_cinit st); reflexivity. Qed.

(* [comment removed for export] *)
Lemma refill_tailK : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a5x a6x a7x s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3x t4x t5x t6 (a3x : word)
    (F : bvmap 5 word) fc (m m1 : amem) (L : alayout) (st st1 : astate) (c lo cntc : Z) (cnt : Z -> Z) (sj fl chunks0 : list word) (stm stn : word) (fj fr0 : list byte),
  let r := get_cls st c in let S := size_of_class c in let n := max_cached c / 2 in let CHK := acache_addr L c + 16 in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  st1 = init_cache st ->
  ATOP <= lo -> lo <= bv_unsigned sp - REFILL_STACK -> tp = Z_to_bv 64 ATP ->
  m3_cells L m ->
  rw_cells asegs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (RI + 72) [C8 stn] ->
  u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells asegs m (al_t L + 2792) [C8 stm] ->
  u32arr asegs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells asegs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  u32arr asegs m CHK chunks0 -> length chunks0 = 16%nat ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  rng RNG FA mfa ->
  AIMG_HI <= al_ctx L ->      (* [comment removed for export] *)
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      refill_ret L RNG sp st c lo fl chunks0 cnt m st2 RNG' m' ->
      implS asegs RNG' (aembed ATOP (KKref k c n st2)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  (* [comment removed for export] *)
  munch ((bv_unsigned sp - REFILL_STACK, bv_unsigned sp) :: ic_W L 1 31)%Z m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
  stk asegs m1 lo (bv_unsigned sp + -32) ->
  rw_cells asegs m1 (bv_unsigned sp + -32) [CB 8 fr0; C8 s1; C8 s0; C8 ra] ->
  rw_cells asegs m1 (acache_addr L c) [C4 (Z_to_bv 64 cntc); C4 (Z_to_bv 64 (max_cached c)); C8 (Z_to_bv 64 S)] ->
  (forall j, 1 <= j <= 31 -> j <> c -> arec_hdr L m1 j (cnt j) (max_cached j) (size_of_class j)) ->
  evtF asegs RNG (fun ms' => implS asegs RNG (aembed ATOP (gfa_tree st1 c n k (KKref k c n))) (epostF Q) ms')
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 (acache_addr L c)) s1
             (Z_to_bv 64 (al_t L + 208)) (Z_to_bv 64 (max_cached c)) (Z_to_bv 64 AINSTANCE) a3x (Z_to_bv 64 c) a5x a6x a7x
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3x t4x t5x t6)
        F (Z_to_bv 64 0x41ff8) fc None m1 (seg_rom asegs)).
Proof.
  intros until fr0. cbv zeta.
  intros E1 CEIL LO TP MC MTX REG EXH STN STATS LSJ STM FL LFL FL31 FJ CH LCH AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFA CXI TIC KONT MU1 WM1 MI1 ST1 FR1 REC1 RECS1. band_lin.   (* [comment removed for export] *)
  pose proof T0 as TB. unfold sclr, KLS in TB.   (* [comment removed for export] *)
  unfold AIMG_HI, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR. box TCX. box SCX. box TSP.
  pose proof (max_cached_range c ltac:(clear -HC; lia)) as [MCR MCE].
  assert (ACE : acache_addr L c = al_t L + 208 + c * 80) by reflexivity.
  assert (GEO : aregion_info L c = al_space_beg L + 137438953472 + c * 128 /\ aregion L c = al_space_beg L + c * 4294967296 /\ afreearr L c = al_space_beg L + c * 4294967296 + 3758096384).
  { unfold aregion_info, afreearr, aregion, K_REGION, K_FREEARR_OFF, K_SPACE_SIZE, ARI_STRIDE. change (2^32) with 4294967296. change (2^37) with 137438953472. repeat split; reflexivity. }
  destruct GEO as (RIE & RBE & FAE).
  assert (WOK1 : Forall (fun iv => (AIMG_HI <= fst iv \/ snd iv <= AIMG_LO) /\ (snd iv <= al_ctx L + 152 \/ al_ctx L + 160 <= fst iv))
                  ((bv_unsigned sp - REFILL_STACK, bv_unsigned sp) :: ic_W L 1 31)%Z).
  { ub TCX. unfold AIMG_HI, AIMG_LO. apply Forall_cons; [cbn [fst snd]; clear -SPR CEIL LO CX0 CX1 T0 T1 TIC Y TB CXI; with_band CX0 ltac:(lia) |].   (* [comment removed for export] *)
    cbn [ic_W]. unfold acache_addr. repeat (apply Forall_cons; [cbn [fst snd]; clear -CX0 CX1 T0 T1 TIC Y TB CXI; with_band CX0 ltac:(lia) |]). apply Forall_nil. }   (* [comment removed for export] *)
  assert (GC1 : get_cls st1 c = get_cls st c) by (rewrite E1; apply init_cache_cls).
  assert (SB1 : a_space_beg st1 = al_space_beg L) by (rewrite E1, init_cache_space; exact SBE).
  (* [comment removed for export] *)
  eapply cells_frame in MTX; [| exact MU1 | exact WM1 | icdj ltac:(ub TSP; rewrite ?RIE; unfold acache_addr; clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y TIC TB; lia)].
  eapply cells_frame in REG; [| exact MU1 | exact WM1 | icdj ltac:(ub TSP; rewrite ?RIE; unfold acache_addr; clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y TIC TB; lia)].
  eapply cells_frame in EXH; [| exact MU1 | exact WM1 | icdj ltac:(ub TSP; rewrite ?RIE; unfold acache_addr; clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y TIC TB; lia)].
  eapply cells_frame in STN; [| exact MU1 | exact WM1 | icdj ltac:(ub TSP; rewrite ?RIE; unfold acache_addr; clear -SPR CEIL LO SP1 SP2 HC T0 T1 Y TIC TB; lia)].
  eapply u64arr_frame in STATS; [| exact MU1 | exact WM1 | rewrite LSJ; icdj ltac:(unfold acache_addr; clear -SPR CEIL LO T0 T1 TIC TB; lia)].
  eapply cells_frame in STM; [| exact MU1 | exact WM1 | icdj ltac:(unfold acache_addr; clear -SPR CEIL LO T0 T1 TIC TB; lia)].
  eapply u32arr_frame in FL; [| exact MU1 | exact WM1 | rewrite LFL, FAE; icdj ltac:(ub TSP; unfold acache_addr; clear -SPR CEIL LO SP1 SP2 HC T0 T1 NF MFA Y TIC TB; lia)].
  eapply cells_frame in FJ; [| exact MU1 | exact WM1 | rewrite FAE; icdj ltac:(ub TSP; unfold acache_addr; rewrite ?Z2Nat.id by (clear -NF MFA; lia); clear -SPR CEIL LO SP1 SP2 HC T0 T1 NF MFA Y TIC TB; lia)].
  eapply u32arr_frame in CH; [| exact MU1 | exact WM1 | rewrite LCH; icdj ltac:(rewrite ACE; clear -SPR CEIL LO T0 T1 HC TIC TB; lia)].
  assert (MC1 : m3_cells L m1) by (eapply m3_cells_frame; [exact MC | exact MU1 | exact WM1 | exact WOK1]).
  assert (AZU1 : azero m1 (shad (aregion L c + c_mapped_user (get_cls st c))) (shlen (3758096384 - c_mapped_user (get_cls st c)))).
  { eapply azero_frame; [exact AZU | exact MU1 | exact WM1 |]. intros _. rewrite RBE.
    assert (B : shad (al_space_beg L + c * 4294967296 + c_mapped_user (get_cls st c)) + shlen (3758096384 - c_mapped_user (get_cls st c)) <= 17594333495296
                /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + c_mapped_user (get_cls st c)))   (* [comment removed for export] *)
      by (rewrite shad_div, shlen_div; unfold ASHOFF; clear -SP1 SP2 HC MU MUX; Z.div_mod_to_equations; lia).
    icdj ltac:(unfold acache_addr; clear -SPR CEIL LO T0 T1 B TIC TB; lia). }
  assert (AZF1 : azero m1 (shad (afreearr L c + c_mapped_free_array (get_cls st c))) (shlen (536870912 - c_mapped_free_array (get_cls st c)))).
  { eapply azero_frame; [exact AZF | exact MU1 | exact WM1 |]. intros _. rewrite FAE.
    assert (B : shad (al_space_beg L + c * 4294967296 + 3758096384 + c_mapped_free_array (get_cls st c)) + shlen (536870912 - c_mapped_free_array (get_cls st c)) <= 17594333495296
                /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + c_mapped_free_array (get_cls st c)))   (* [comment removed for export] *)
      by (rewrite shad_div, shlen_div; unfold ASHOFF; clear -SP1 SP2 HC MFA NF; Z.div_mod_to_equations; lia).
    icdj ltac:(unfold acache_addr; clear -SPR CEIL LO T0 T1 B TIC TB; lia). }
  clear MC AZU AZF.
  rewrite <- GC1 in REG, LFL, FJ, AZU1, AZF1, MU, MUX, MUM, AUM, NF, NFA, MFA, MFAM, RFA.
  eapply (refill_tail_spec RNG k Q ra sp gp tp) with (lo := lo) (L := L);
  try lazymatch goal with
       | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- AIMG_HI <= al_ctx _ => assumption   (* [comment removed for export] *)
       | |- stk _ _ _ _ => exact ST1
       | |- ATOP <= _ => atop_facts; exact CEIL
       | |- mem_inv _ _ => exact MI1
       | |- m3_cells _ _ => exact MC1
       | |- rw_cells _ _ (bv_unsigned _ + _) _ => exact FR1
       | |- rw_cells _ _ (acache_addr _ _) _ => exact REC1
       | |- rw_cells _ _ (aregion_info _ _) _ => exact MTX
       | |- rw_cells _ _ (aregion_info _ _ + 16) _ => exact REG
       | |- rw_cells _ _ (aregion_info _ _ + 68) _ => exact EXH
       | |- rw_cells _ _ (aregion_info _ _ + 72) _ => exact STN
       | |- rw_cells _ _ (afreearr _ _ + _) _ => exact FJ
       | |- rw_cells _ _ (al_t _ + 2792) _ => exact STM
       | |- u64arr _ _ _ _ => exact STATS
       | |- u32arr _ _ (afreearr _ _) _ => exact FL
       | |- u32arr _ _ _ _ => exact CH
       | |- Forall _ _ => exact FL31
       | |- length _ = _ => first [exact LSJ | exact LFL | exact LCH]
       | |- azero _ (shad (aregion _ _ + _)) _ => exact AZU1
       | |- azero _ (shad (afreearr _ _ + _)) _ => exact AZF1
       | |- a_space_beg _ = _ => exact SB1
       | |- rng_aimg _ => exact RIMG
       | |- rng _ _ (bv_unsigned _ - _) => exact RSTK
       | |- rng _ (aregion_info _ _) _ => exact RRI
       | |- rng _ (afreearr _ _) _ => exact RFA
       | |- rng _ (al_ctx _) _ => exact RCTX
       | |- rng _ (al_t _) _ => exact RT
       | |- @eq word _ _ => first [reflexivity | exact TP]
       | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
       | |- forall st2, _ => idtac
       end.
  all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
            first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TIC TB CXI; lia]).
  (* [comment removed for export] *)
  intros * TR. eapply KONT. exists m1. split; [exact MU1|]. split; [exact WM1|]. split; [rewrite <- E1; exact TR|].
  intros j Hj Hjc. unfold refill_tail_ret, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP in TR. cbv zeta in TR.
  destruct TR as (_ & mu' & mfa' & ncnt & sj' & stm' & stn' & _ & MUB & _ & _ & NC0 & _ & _ & NEWB & NEWM & _ & NLE & _ & _ & _ & _ & MUT & WMT & _).
  eapply cells_frame; [exact (RECS1 j Hj Hjc) | exact MUT | exact WMT |]. cbn [disjoint_from cells_size csize Nat.add].
  rewrite RIE, RBE, FAE. unfold acache_addr.
  assert (B1 : shad (al_space_beg L + c * 4294967296 + c_mapped_user (get_cls st1 c)) + shlen (mu' - c_mapped_user (get_cls st1 c)) <= 17594333495296
             /\ shad (al_space_beg L + c * 4294967296 + 3758096384 + c_mapped_free_array (get_cls st1 c)) + shlen (mfa' - c_mapped_free_array (get_cls st1 c)) <= 17594333495296
             /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + c_mapped_user (get_cls st1 c))
             /\ 0x2008fff7000 <= shad (al_space_beg L + c * 4294967296 + 3758096384 + c_mapped_free_array (get_cls st1 c)))   (* [comment removed for export] *)
    by (rewrite !shad_div, !shlen_div; unfold ASHOFF; clear -SP1 SP2 HC MU MUB MFA NF NEWB NEWM; Z.div_mod_to_equations; lia).
  destruct B1 as (B1 & B2 & B3 & B4).
  ub TSP; clear -SPR CEIL LO SP1 SP2 HC T0 T1 MU MUB NF NC0 MFA NEWB NEWM NLE MCR Hj Hjc B1 B2 B3 B4 Y TIC TB. lia.
Qed.

(* [comment removed for export] *)
Local Ltac acc_hint ::=
  lazymatch goal with
  | |- acc_in _ (Z_to_bv 64 (acache_addr _ _ + _), _) =>
      lazymatch goal with RTH : rng _ (al_t _) 4096 |- _ => solve_acc_with RTH end
  end.
Lemma refill_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st : astate) (c lo : Z) (cnt : Z -> Z) (sj fl chunks0 : list word) (stm stn : word) (fj : list byte),
  let r := get_cls st c in let S := size_of_class c in let n := max_cached c / 2 in let CHK := acache_addr L c + 16 in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - REFILL_STACK ->
  mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 (al_t L + 208) -> a1 = Z_to_bv 64 (acache_addr L c) -> a2 = Z_to_bv 64 AINSTANCE -> a3 = Z_to_bv 64 c ->
  m3_cells L m ->
  rw_cells asegs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells asegs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (RI + 72) [C8 stn] ->
  u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells asegs m (al_t L + 2792) [C8 stm] ->
  u32arr asegs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells asegs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  u32arr asegs m CHK chunks0 -> length chunks0 = 16%nat ->
  azero m (shad (RB + mu)) (shlen (K_FREEARR_OFF - mu)) ->
  azero m (shad (FA + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
  (* [comment removed for export] *)
  a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
  0 <= au <= mu -> mu <= K_FREEARR_OFF -> mu mod K_USER_MAP = 0 -> au mod S = 0 ->
  0 <= nf -> nf <= au / S -> 4 * nf <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 ->
  0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP -> al_space_beg L mod K_ALIGN = 0 ->
  sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP -> al_t L mod 4096 = 0 ->
  (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
  (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
  (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
  (* [comment removed for export] *)
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 -> rng RNG RI 128 ->
  rng RNG FA mfa ->
  (* [comment removed for export] *)
  (forall j, 1 <= j <= 31 -> arec_hdr L m j (cnt j) (max_count st j) (if a_cinit st then size_of_class j else 0)) ->
  AIMG_HI <= al_ctx L ->      (* [comment removed for export] *)
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  (forall st2 RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
      refill_ret L RNG sp st c lo fl chunks0 cnt m st2 RNG' m' ->
      implS asegs RNG' (aembed ATOP (KKref k c n st2)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  implS asegs RNG (aembed ATOP (cache_refill_tree st c k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 refill_entry) fc None m (seg_rom asegs)).
Proof.
  intros until fj. cbv zeta.
  intros ST CEIL LO MI TP -> -> -> -> MC MTX REG EXH STN STATS LSJ STM FL LFL FL31 FJ CH LCH AZU AZF SBE HC MU MUX MUM AUM NF NFA MFA MFAM
         SP1 SP2 SP3 CX0 CX1 T0 T1 TAL TCX SCX TSP RIMG RSTK RCTX RT RRI RFA RECS CXI TIC KONT. band_lin.   (* [comment removed for export] *)
  pose proof T0 as TB. unfold sclr, KLS in TB.   (* [comment removed for export] *)
  rewrite cache_refill_tree_gfa. cbv zeta.
  change (fun st2 : astate => k (put_cls c (cls_set_count (max_count (init_cache st) c / 2 - 1)
     (cls_set_num_freed (c_num_freed (get_cls st2 c) - max_count (init_cache st) c / 2) (get_cls st2 c))) st2) true)
    with (KKref k c (max_count (init_cache st) c / 2)).
  replace (max_count (init_cache st) c) with (max_cached c) by (unfold max_count; rewrite init_cache_cinit; reflexivity).
  (* [comment removed for export] *)
  pose proof (@refill_tailK RNG R k Q ra sp gp tp) as TK.
  unfold AIMG_HI, AINSTANCE, K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, refill_entry in *.
  change (2^37) with 137438953472 in *.
  word_range sp SPR.
  pose proof (RECS c ltac:(clear -HC; lia)) as REC. unfold arec_hdr in REC.
  pose proof (max_cached_range c ltac:(clear -HC; lia)) as [MCR MCE].
  assert (ACE : acache_addr L c = al_t L + 208 + c * 80) by reflexivity.
  pose proof (munch_refl [(bv_unsigned sp - REFILL_STACK, bv_unsigned sp)]%Z m) as MUN. pose proof (wmono_refl asegs m) as WM.
  iprefix.
  carve_frame 32%nat ST.
  refresh RSTK.
  box MTX. box REG. box EXH. box STN. box STATS. box STM. box FL. box FJ. box CH.
  step. step. step. step.                                      (* [comment removed for export] *)
  step. step. step.                                            (* [comment removed for export] *)
  unfold max_count in REC, RECS |- *. revert REC RECS. destruct (a_cinit st) eqn:CI; intros REC RECS.
  - (* [comment removed for export] *)
    rewrite sx32_lit by (clear -MCR; lia).
    step. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by (clear -MCR; lia); [exfalso; clear -K0 MCR; lia|].   (* [comment removed for export] *)
    unbox MTX. unbox REG. unbox EXH. unbox STN. unbox STATS. unbox STM. unbox FL. unbox FJ. unbox CH.
    eapply TK with (st := st) (lo := lo) (cnt := cnt); try eassumption.
    all: try lazymatch goal with
         | |- _ = init_cache _ => unfold init_cache; rewrite CI; reflexivity
         | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
         | |- munch _ _ _ => eapply munch_weaken; [| exact MUN]; unfold sub_fp; cbn [outside]; clear; intros x Hx; tauto
         | |- forall j, _ => intros j Hj Hjc; pose proof (RECS j Hj) as RJ; unfold arec_hdr in RJ |- *;
               eapply cells_frame; [exact RJ | exact MUN | exact WM |]; cbn [disjoint_from cells_size csize Nat.add]; unfold acache_addr; clear -SPR CEIL LO T0 T1 Hj TIC TB; lia
         end.
    all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
              first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL LO CEIL TIC TB CXI; lia]).
  - (* [comment removed for export] *)
    rewrite sx32_lit by (clear; lia).
    step. if_lit.                                              (* [comment removed for export] *)
    zstep.                                                     (* [comment removed for export] *)
    setreg 11 (Z_to_bv 64 (acache_addr L 1 + 8)) ltac:(unfold acache_addr; f_equal; clear; lia).
    do 7 step.                                                 (* [comment removed for export] *)
    replace (Z_to_bv 64 32) with (Z_to_bv 64 (32 * 1) : word) by reflexivity.
    replace (Z_to_bv 64 (-15)) with (Z_to_bv 64 (1 - 16) : word) by reflexivity.
    step.                                                      (* [comment removed for export] *)
    eapply evtF_cut.
    { eapply (initcache_loop_spec RNG 31%nat 1 L cnt); try reflexivity; try eassumption; try (clear -T0 T1 TIC TB; atop_facts; lia).
      intros j Hj. pose proof (RECS j Hj) as RJ. unfold arec_hdr in RJ |- *. cbn [negb] in RJ.
      eapply cells_frame; [exact RJ | exact MUN | exact WM |]. cbn [disjoint_from cells_size csize Nat.add]. unfold acache_addr. clear -SPR CEIL LO T0 T1 Hj TIC TB; lia. }
    cbv beta. intros ms' (a1' & a3' & a5' & t3' & t4' & t5' & m2 & -> & MUL & WML & MI2 & RECS2).
    pose proof (RECS2 c ltac:(clear -HC; lia)) as REC2. unfold arec_hdr in REC2.
    step. rewrite sx32_lit by (clear -MCR; lia).               (* [comment removed for export] *)
    step.                                                      (* [comment removed for export] *)
    unbox MTX. unbox REG. unbox EXH. unbox STN. unbox STATS. unbox STM. unbox FL. unbox FJ. unbox CH.
    eapply TK with (st := st) (lo := lo) (cnt := cnt); try eassumption.
    all: try lazymatch goal with
         | |- _ = init_cache _ => unfold init_cache; rewrite CI; reflexivity
         | |- _ \/ _ => first [unboxed TCX | unboxed SCX | unboxed TSP]
         | |- munch _ _ _ => eapply munch_cons_trans; [exact MUN | exact MUL]
         | |- wmono _ _ _ => eapply wmono_trans; [exact WM | exact WML]
         | |- stk _ _ _ _ => eapply stk_transport_disjoint; [exact ST | exact MUL | exact WML |]; apply ic_W_disjoint_gen; [unfold acache_addr; clear -SPR CEIL LO T0 T1 TIC TB; lia | clear; cbn; lia | clear; lia]
         | |- rw_cells _ _ (bv_unsigned _ + _) _ => eapply cells_frame; [exact FR | exact MUL | exact WML |]; cbn [cells_size csize Nat.add];
               apply ic_W_disjoint_gen; [unfold acache_addr; clear -SPR CEIL LO T0 T1 TIC TB; lia | clear; cbn; lia | clear; lia]
         | |- forall j, _ => intros j Hj Hjc; apply RECS2; exact Hj
         end.
    all: try (unfold K_NUM_CLASSES, K_FREEARR_MAX, K_FREEARR_MAP, K_FREEARR_OFF, K_USER_MAP, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN; change (2^37) with 137438953472;
              first [assumption | clear -MU MUX MUM AUM NF NFA MFA MFAM HC SP1 SP2 SP3 CX0 CX1 T0 T1 TAL LO CEIL TIC TB CXI; lia]).
Qed.
End CANSEC4.
