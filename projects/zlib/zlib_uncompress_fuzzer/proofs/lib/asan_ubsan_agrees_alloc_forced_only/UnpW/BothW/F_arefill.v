(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *) (* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import MM_syscalls WStr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg AProto ABase AKit AKit2 ARep ARepKit ARepFrame ARefill_iface RT_stubs F_apoison F_acache F_aalloc3 F_ammap F_aensure F_apopulate F_agetfrom.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_arefill () := KReplay.lz_vm "#%SGC99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4LibA5ExecF9footprintI47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I:!u@yUnpW5BothW5ABase7alayout00I45stdpp9bitvector;definitions2bv00K!u%=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!wr<6option00!sH25Logic2eq00C56Stdlib6ZArith6BinInt1Z6to_nat!sF<3sub!vP>Z02!tC83and!tD>2leC!y2~!y2%9F_arefill8arec_hdr!u@@1!}/z3Lib3Mem7mem_inv!up~!up&4BImg5bsegsC!}9~!}9/4sclr!t;~!t;1al_!zq>add!x9~8RunConst4ATOP!#7S~!#7S$3rng!vw~!vw1iclr!uI~!uI&4evtFI!#5v9?!s<2>Riscv!sE+=machine_state!#5J;x00!xr~6MState2MS!t3~5Frame3mkRC!#:t?7Z_to_bvK!#8nB2!t{z6Common8PropExec7seg_rom!v:~!v:%5munch!#9@~!#9@24ic_W!uN~!uN&wmono!}>{Spec8AsanCtrl:max_cached!t>~!t>,=size_of_clas!#:<~!#:<%4ARep;a!uX$_addr!#9,<mulK!#G5?1!|N~mon7RunDraw:atop_rangeC4!t{&9micromega;ZifyClasses7rew_iff!uJ>ax!sjB5mkrel!#DN<of_natC!#6d67iff_sym!sc34Znat5Nat2Z7inj_iffK!#Ep:1!tmEapp!sK68ZifyInst@!tp%_!#FG$_eq!uB<8max_spec!#9&8or!#F0?t!y3<4list02I!ts5:ZM!uK,!sw$!yL$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!#Gw?3!|]A2!u{N1!wCB!#M3<!sF%!w776VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!wUC7!sQ'0C!su;5eK!#T=/!u|3uni!t\?4kind01!t|F6!sJF5!sJF4K!ulL1!zE>5PExpr!sI8!st13Op2!tg8!sp24!sIE2K!w,A!t[J!sMJ3!vkF3!y-<8B!sJ&!sH6!|{-CZ!sT$Checker_sou!yc?bool!#Y?-!sF81!t@A=!t@0!sR6!|S&4find!#9X=8inj_succ!sJ>9is_nonneg!#CA~Frame:munch_refl!v^=prod!v^?!sF$1!tz~!tz&wmono!tz$!t:~4Step8rw_cellsI!uK~Cells4cell00K!t6~!t6-2!t6~!t6/1!#B_78eq_ind_r!#O?~!#O?-v_sltiu!#QF@9bv_signedK!#edC1!sqAD!#R9%_obligation_1!#Fl<b2z!sC=ltb!t;A;bv_un!u0%!#SxAbv_wrap!w[86!w[%!|`~7ZBridgeBinr64!u&+_lit!tD~!tD'6zr_lit!#;mD7!wR=pow!tx~!tx';!zm&_b2z!#kT@3Sem5alu64K!sN@5Instr5aluop05!#lPH4sext!}W~!}W/9alu!}Y&!#T{yLibA5StepF<sf_evtF_step!vUHinstr08K!vUItree02!sSO1!#^@C1C!#bSX:fetch_word!#A+A2!t0Z8is_ecallI!vhM0!z?BDecodeC:d!s-$_any!}'~8!y'$ast8sf_congTK!v$Y>!#f_&result!xD4!#6d$4Tru!x`$!}eL!#<1<trans!}X~!}X/8alu_addi!#BP~StepD!#8e'!#<2&!#o}|!u[35!t;~!uX,F!uX7!#AB~!#AB0!x7&!#5PM:!ti~!ti/6v_slli!#`b<shift!#a&=modulo!x-~!#pN%A!#@I-_wrap!~-N!$&?I4z!#<m~!#<m0!~;$slli!y'N9!#A?~!#A?&!|/'eqm!#dL<ltb!#dL6!#;$+8BoolSpec!#dV=>pow_po!#Sv&I!#7b<!sj=:pow!#T^&!#E<49SatDivModCZ_mod!sP&!sW'!s{;7div_mod!#8T73no!$#6=div!sC<=mod!uf$bou!#WN4!sM1neg!sM25!uH$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!yU}9LiaTuning9zify_doneK!#Zs?!#f2/3!#]vC!#h5%5!sOK7!#^IE7!#K_D3!sIE5!zw85Fals!zx?9mod_smal!#6[<?!#6{$_mul_pow2!#8b~!#8b0addi!#EtZstore_ok!sfZ<write_to_mem!sjK6BvBase=Z_to_le_bytes!#O-Elow32!{}~3Mem2wa!t0~3Mem3le4!y~=add_assoc!#Du~StepD!#`G&_!xq'_a!#3z~!#^3$7cell!t7~!t7+5csize!vc~!vc$>!vZ%!{#$_4'!#\K@6!#Hy~!#Hy39b_adds!#9?~!#P&,=sf!y^&goa!$&L,5Lists7ListDef6Forall!$3v{!$9@,6acc_in!t7~!#X|%=rng_acc_litZ'!upC!#zm,!sG90!#E8M7!sRHmsize03!xt~!xt+@sf_install!x|%I!#7{C4core!ulC!sO,1!u=~!u=+7sf!#pJ~!yS-Beff_fp!|I&intro!v$E3eff!v#|!tk-;sf!{?$conv!$2E8f_equal!#jL;sym!#7$~Step>!#:e'!#HO$!#9N~ells:!#;z%!#9S~!#9S%D!$O}%!y4&c!#A]$!tC~StepA!#>U3!vq~!vq%6!uP~!uP-!y@,write!uM~!uM%8cell_up!zR~b3TacA!wo%lb_of!{k&!#jL;length!t_~!t_-u!t_-!t?~Tac5dfact!t3~3Tac?!}<&tx!#7N%!t=~Tac4ib!$6v$!#W{6an!$+t~!vs&ib!~[~!t3&9!vs+!t7~3Tac6wds_okI!vR~Tac5wdesc!$,z~!t5/!xp~!xp$>!$4`$!#U8$w!#<I~!$3|$;!$3|$!t>$!#FXM4!u}~!#T^%8!t1~!#Gc/!{u$8_direc!#Nv~!#Nv/addr_ztobv!t@~!t@+6!t@$2C3!#S1$7tactics<!#Dz%_help!$ZW~!$ZW%ARep!z4%!#>R$frame!#bdE!$<k~!$<k$=disjoint_from!#OuM5!sRG;branch_cond!$%l<!#px06bv_eqb!y4~!y4+!$#J&!#ON~!#ON'<sf_!v,&pc!#m<<eqb!#vP<eqb_eq!$WRA;!$Z,%_re!|r{!$}[-evtF!#lB%!#>|52ex0!$;q<7eqb_neq!tu~!tu0mono!$e~~!$e~2@!#:s$cons!$+M~!#:u4!t;%!y^>_d!#wH36Specif7sum!$Mp$!vH~!vH4Cic_W_!#4;'below!#kkD2w!$pm~!$pm%6w0!$@b}!$F[5divu!usF7mul_div!#@LHulop06!u;~!u;0w!u;%!#9FMC!#9FS5!#9FLltu!tYN!#cD~!#cD'7sf_btgt!|s~!|s45mc_3!#74=add_0_!$nZ<6ltb_l!u%~!u%5;!{u&!}8$!#;{;le!#;{=leb_le!sc=od!$&O<!$4R$r!y#~!$L>-div!vz~!vz46mc_mid!#?5'!us&:!s,%_dec;Z_lt_le_dec!#eN79False_in!$/785proj2!uJ~!uJ8!#{9>!{%$!$u$7!$2//div!$2/0!$,2J1!#6`~!#6`,6v_sr!$80I!$:G$7!th~!th/!$9t$rli!t>~!t>/5v_sll!}X~!}X'9zr_!~m~!$Cb9!uR}!yi8a!yiO8!yi~!yi6a!yi~!yi3a!$<4=4la!$_?~!$_?':zr_mod_any!w[N:!z\~!z\4and!#8+~!#8+2!%1,$f!#Xl$!#9N~!#9N7bi!#8UK!$=r>3Pol!$}d7!sG03".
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
Definition refill_entry := 0x42000.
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
  rw_cells bsegs m (acache_addr L j) [C4 (Z_to_bv 64 cnt); C4 (Z_to_bv 64 mc); C8 (Z_to_bv 64 cs)].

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
  mem_inv bsegs m -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
  rng RNG (al_t L) 4096 ->
  iclr (al_t L) 4096 ->      (* [comment removed for export] *)
  evtF bsegs RNG (fun ms' => exists a1' a3' a5' t3' t4' t5' m',
      ms' = MS (mkR ra sp gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) s0 s1 a0 a1' a2 a3' a4 a5' (Z_to_bv 64 15) (Z_to_bv 64 1024)
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6) F (Z_to_bv 64 0x420f8) fc None m' (seg_rom bsegs)
      /\ munch (ic_W L i d) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ (forall j, i <= j <= 31 -> arec_hdr L m' j (cnt j) (max_cached j) (size_of_class j)))
    (MS (mkR ra sp gp tp (Z_to_bv 64 16) (Z_to_bv 64 17) (Z_to_bv 64 512) s0 s1 a0 (Z_to_bv 64 (acache_addr L i + 8)) a2 (Z_to_bv 64 (32 * i)) a4
             (Z_to_bv 64 (i - 16)) (Z_to_bv 64 15) (Z_to_bv 64 1024) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x420a4) fc None m (seg_rom bsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_arefill ()) [] "#;[rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4g0000g001\S10g002;Q!s-%\S11g003:S12Q11Q11pB1!sR%4lS13g005OS14g005mS15Q!s%1g006RS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=Q!s%dg0077Q!t\$7cS1>!tS$!tK&?O1S1@Q1=O2S1AQ13Q14Q!tR%BO1S1C!sf%8HS1D!sD'8!sa%EO!ul&S1Fg008jS1GQ10fMg009DS1Hg009dS1Ig00:AS1J!s~&KfLO2O1S1LO3S1Mg00:_S1Ng00;:S1OQ1J!tl$fMO2Q1OfM!s7$>!s%-!u1&PO1S1QO1S1RO1S1SO2O2S1T!wV$NQ1OfOf0!si%0Q1SO2S1UO2g00;VS1VfOf4f1fNf1O1g00=KS1WQ1WO6!uI%i201jpB1120S1Xg00=iS1Yg00?PS1Zf3O2S1[g00A=g00BjS1\fOO1!tx$!x[3Q!x;%]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO2S1dQ1Og00DWS1eQ1\fPO1Q1c!u&$E4S1fp,2rcO1O2S1gg00F]S1hfUQ1\fQ!sP%3g00HCQ1\fR!sa&S1ig00J0S1jQ1ZfWg00KWS1kg00L^S1l!y:'!s/SF!s%$NQ1GQ1kf7g00M8S1mg00N]S1nfYfXfWfVg00PBS1oQ1<!v:$!{G$pO2S1qQ!s<,>!yi$S1rO1S1sO2S1t!sD-!vM$uO2S1vfUfTfSf6fRf5fQf4!sL-!xv$wO2S1x!s<-!w+$yO2S1zfLfKfJfIfHfGfFfEfDfCf3f2f1fMOOfB!s\-!x#+>!s%1!xE2>!uF&{O1!s$,S1|O1S1}O1S1~O1S20!sB-21O2S22fAg00PhS23Q1=O1S24f0g00QJS25Q1ZO1O7O3S26Q!{{$S9S27g00T`S28f[f\f]O3f@f0O3!sG%VQS29Q1Z!s:+Q1YQ1Zf0O2S2:!{u,]!{u%UO2Q1Vf]!uq$\!{f&X8S2;!s2&YhS2<f1O1!{s'!{n%!|m$2=O2O2i212m'pB0121O2i223t5!s5%!sC$33t4!s5%3O2i243t3!s5%4O2i253a!sS&5O2i263a!sD&6O2i273a1!s5%7O2i283ms!s5%8S2>Q1mQ1nfQfPfOfNQ1qQ1tQ1vfMfLfK!x/'eg00[[S2?fSfTO2!x@$8O1S2@O2O2fJ!sN%g00]NS2AQ1KfT!s?$I!sg'IfTQ1pO2O2Q1xQ1z!y@$BfAf@f?f>f=f<f;!y\'OOf:!yP4>!s/1|O1S2BO1S2CO1S2DO1S2E!y&,FO2S2Gf9Q24f8Q!xp+S2HO4!wF+!s+Ji291m!wu$9i2:2fc!s2$:i2;1F!s1$;i2<3s11!s3$<i2=3s1!xN%=i2>2s9!s2$>i2?2s8!s2$?i2@2s7!s2$@i2A2s6!s2$Ai2B2s5!s2$Bi2C2s4!s2$Ci2D2s3!s2$Di2E2s2!s2$Ei2F2t!sb%Fi2G2t!sb%Gi2H2t!sb%Hi2I2t!sb%Ii2J2a!s>%Ji2K2a!sn%Ki2L2a!u&%Li2M2s!uC%Mi2N2s!s>%Ni2O2tp!s2$Oi2P2g!s2%Pi2Q2s!s2%Qi2R2ra!s2$Ri2S3cnt!s3$Si2T1L!s1$Ti2U1i!s1$US2Ii2V1d!zK$V!|d$!#>9/!#<b1!s%[AQ1CQ1FQ1G!#?Q$]kS2JQ1LO3S2KQ1TQ1XQ1[Q1dQ1gQ1hfT!#8M-Q1ig00^JS2L!#8z%!~Y%!#:69!s%V>!s%:!sA>!s%%RO1S2MO1S2N!{]%OO1S2P!{m,QO1S2R!#6I-!s$YQ!#;n,!uq$!s5'!u{~!u{&>Q2!u]$S!tb3S2TO1!s$R2O2S2Ug00`;S2V!x~%Q2JQ1HQ1IQ1KfUO2S2WO1S2XO3!sF$1Q1Wg00`bS2YQ1WQ2WO2S2ZO3S2[g00a?S2\Q10!sO$GQ10O1g00adS2]!se%O1!sD$0g00bD!sx&2]f1O!s,$0O1!t6&0f1f0O3g00ba!s1$2O3i2W1y!|&$Wi2X1x!s1$XS2^!u&$Wg00cDS2_!ts%O2S2`Q2X!t/$YQ1Wf0O2!sX'aQ!uL%bg00c^S2c!sZ$!u+%1!uu$1f0!sS%Q2]Q2ag00dCS2dQ2W!s%$!t3$2WO2O<S2eO<f8O4Q!ux$e0S2fQ1W!v`&VO2S2gO2g00eRS2h!#<=$elS2i!v]$gO2!u|'Y!s7'S2jQ2gO3O2!|i&2g!uG$!sO'jQ1WO3O2O2!s[&!t9%!ui$kO2S2lQ11p-0!s%%!uK%g00fHS2mg00fhS2ng00gTS2og00h@S2p!sI%hiS2q!t2$JO2S2rQ!s?'iRS2s!s1%j;S2t!s1&\S2u!#GR$2S2vQ!sb$g00k:S2wQ2wQ2JO!zY$xO2S2yO3S2zQ!sn$Q!sT'!sL+2S2{O3S2|O3!xe$kYS2}!vV$lES2~Q2nO1!s?$leS30!s5$g00mES3!wz$3!u[&mcS32Q11f2O2S33f2g00nAS34!z:$O4f1Q!s2+g00n_S35!s5$g00o=S36g00oaS37!s;&10LS38g010kS39Q39g011KS3:g011kS3;Q!sQ&Q38Q!sG$Q!sB$2OS3<!sB:33S3=!sB;WS3>!uA$14BS3?!{3+3@g014eS3Ag015LS3B!um$!sG%KO2S3Cg015oS3D!s9$6O2S3EO3S3FO4g016RS3GO7Q!tH9Q!tC$Q!sb&7O2S3Hg0172S3IQ3FO4Q3GO7O7Q!uK9!s|BFg017YS3JQ3@!sq&S3Kg018@S3L!s`7f4O6S3M!tA$23Q39O1Q36!tIV@Q3IQ3H!tD&!srD!uT:!tr95O6S3N!tOBEQ3J!wm'SO2S3O!ux+PO7S3Q!tb,!t496O6S3RO8O8O8g018d!sL,:O2S3Sg019Ff0f2Q2_g01:8S3Tg01:XS3UO2S3VQ1GQ!s9$;8f0f2O2Q3UO3dg01;d!yv%f1O3O4S3Wi2Y4__ffpB212Yi2Z8__varmap!s8$Zi2[5__wit!s5$[i2\4__x1pB012\i2]4__x!#6d$]i2^4__p!sB%^i2_4__p!sB%_i2`4__p3!s4$`!#4Y1Q2hQ1NQ!#5w$!#51$0O2S3X!#5X&f1Q3X!#5u,3X!|1$f2!#Gv$!#:D%f2O3Q1Nf5Q1Of2!wC&YO2f7!#FX712\!s+$]!s+$^!s+$_!s+$`f0Q!#R9$[Q1kQ!#R/k!#K0%^f]f\f[!#K0+ZfYfXf6fWf5fVf4!#J?%!#KW%!#KN$!#Ps%!#Pi$ROOfGQ22fFQ24f0!#IU+!#Ng$27Q28f`faQ2JO3fE!#O#&!#O6$!s5$S3Z!s8$!#O/,b!#O//b!t7$a!#==$;!s,%!#N}9O2!#<U%1!s-&!s6'3!s-&4!s-&5!s-&6!s-&7!s-&8!v6&V!#T8$!v6,RfQfP!#N@'Q2?fXfYO2Q!#N3%O!sA&!#N-$Y!s:$N!#N-+Y!#N-0!#TR0!#N8$!vy&OOf?Q2Gf>Q24f=!vm-4Q!#\$,Y!zL-1WO3S3[f1fYf2f3f;O8i2a7__arith!|9$ai2b3z12!s3$bi2c3H!s3&ci2d3HD0!s3$di2e1H!s1$ei2f3TIC!v3$fi2g2RT!s2$gi2h2T!|f%hi2i2T!#@9$ii2j2MI!s2$ji2k4RECS!s4$ki2l1!s?%li2m2HD!s2$m!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!tk%!st%E!s+$F!s+$G!s+$H!s+$!tF%J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!u5%!um%UQ10Q2I!za$!#M+~!#G+%wfNO1Q1LO3!#M$5V!#M$1Q!#L{+2Uf6fUQ!#Gu+wfWO1Q!#Gg-eQ2]!s;$!yb&O2Q2ZO3S3\Q!#Gc2Q!#G^,2^!ss'!sk$f0!sf,S3]!vB$XS3^!t'&O1Q2c!#H:$!#6U&wQ2]Q2]Q3^g01<CS3_fW!tY'!#FP%!sa%2O<Q2XQ2bQ!#FZ'3\g01<gS3`fXO1!{o$!sb$X!u5%f!s5$kO2!#7c/!s7$!#F3%lQ2k!#FQ-k!#FQ/l!#FQ8X!}h%1!#8j%!#D5%Q!#D-%Q!#Cp$!uv$aQ!#CN%!#=qh3O6S3bQ!#=9$c!#=9+!#A4V!#>@$E!#?i&3PO7O8Q3SQ3W!#<U$!#<I$!#<@$!x5$\!s+$^!#;X&Nf1!#70%NQ1Of!uh$!s/$!#:s%dO2!#:e3^f0!#4\-ZO2fZf<O3!#4;$!#44$!#4,&n4cstr!s4$n!#44$!#8D$Tf9fUfSfUO1Q!#i0%!y>&1e!s%$\!sA%J!#Qq3!s+%!#jb$3eO1S3f!#Q%$S3g!s,%hO2Q2AfV!sd4?O1S3i!sT'jO1S3kO2O2S3l!yE,?fUfVO2Q3lO3g01=LS3mQ2mg01?8S3n!{W%O2S3og01?XS3p!{j&!#9-$VfWO2S3q!tK$7O1S3rO2Q1eQ3q!#8t$4Q2~Q3oO1S3sO3S3tf;O2Q27Q3tf;f;!tC$@8Q1Zf<O2S3u!#<;%<f<O3S3v!t8$=!#>+&O!#?s$2S3w!#?q$2@O2S3xO2S3y!uH'A!v#'!vS&z!{n$!x+&!|#$S3{Q2;f]O1O3S3|g01AdS3}Q1Zf2Q2?f]f^O2!u{%CMS3~g01E5S40!#;I$f\f^!~8$1Q2mQ3~Q!s?'!#J|$41O1S42!sB%g01F]S43Q!s<%!v'%~!tF$45O3S46O3O4S47Q!#>m&Q1ef`!#4=+!#>z/`f5f1f_f1!y\,!#>r-S48!#gr%4O2S49Q27!tT$oQ!w{2`faO2S4:Q!ws'4:!ws'3sO3fEf!tj$;!wR&Ff6O3S4<g01HES4=Q1=g01HcS4>!v0&9O2S4?g01JRS4@Q14Q15Q!zl$4AO1S4Bg01K:S4CQ4B!uR'g01K]S4D!s9-O2O3S4E!#4X$=!x>$=f!v{&g01LPS4Fg01LmS4Gf:!s\-1S4HO2S4IO3i2o1b!~S$oS4JQ!t|$!we&4FQ4Gg01MJS4K!s7$?O2g01N4!#g7&!#8P$4LO2!s/%MQ4J!}^'!#9W'!#9q%!s6%Q4LO3S4NdQ4Ng01NZS4O!sE/!#9v%!tQ0Q!tL%!vY%;O2S4P!xW%!t,%!sO,f;!uZ1QO2S4RO3i2p1z!uZ$p!uW$1f:!t78!#:v-!t&$4RO!#JG$p!uL$=Q4IO2!t]0:O2S4SO2S4Tg01O6S4Uf:g01PlS4Vf:!#<{/fO1!#]v+dO2S4WO1S4!#=52f!#=50YQ1WQ4W!xZ%Y!#==EfO1Q!#<z$f!#<zAQ3_ff!tA'!#<u'f!#<u%4XQ2aQ4W!si&!#]<@Q2dQ4WQ4!#]7&!u#$<O<fGO4Q4YQ3`fg!#=S-g!#=S,!v/%fO2S4Z!#=]1!s7$1!#];,4ZO2S4[Q4Z!#=h,4Z!#=h-4[!#=h8g!#=h%!tD$!#55%>!t>0!s;-!tB,!s;,S4\f>!tE,f>!{K44\!s9+!tN,!sg&?!tK%!#?26!#?$[!#V~B!#>;,S4]!#V,L2@O2S4^!#Yr'S4_!#?oB!t,GAg01RVS4`Q!#\-'3zO2S4aQ1<O3S4b!t@-c!#@8BQ!#8Q+W!$%A+!#NQ$!s?,1O2S4dQ2if1g01S9S4eQ3z!w\$;O1S4!z5$!y1$S4h!#@Z-f0fAf>O2!#MZ&q3z1!#@R$qi2r3H!s3&r!#@_-!#@W0O2O6Q4Lf0O6i2s2H!#M~$s!#3~%4M!#4%/9!#4%0S4iO3eQ4>Q4?!s@,g01SV!s80O6g01UES4jg01UmS4kQ4?g01VYS4lQ4B!t/$EO3S4mO3S4ng01WDQ4?Q4B!s>$O6!t]'nQ4iQ1=eO3g01Y5S4oQ1Zfh!#Vvvifhfgff!#Sf+efdfcf6fbf5fa!#Vv'\f[!#W8%W!#TA&!#Vv%]OOfRQ22fQ!#Vv=kflQ2wfnO1O3fP!#Vz0!s5,!#Vw,m!#>{/m!t8$l!#Vw~!#Vw+S4pQ1nfaf`f_f^!v7,!#Z>%!#Vw,cfd!#Vw'S4qfZ!#Vz/dO2S4rO2S4sfY!#W$+dQ1pO2S4tO2S4u!v}&TfS!#X#$!#Z{+!sr'<fd!zC%vQ4Sf9fUOO!$#@&!z9$!#s;32BO1S4wO1S4xO1S4y!#rG&S4!~?${fI!#~?/Q4CQ1!#@V$>!#I,&!$#A-!#t57!sG+QO1S4|O1S4}O1S4~O!#sb/S50!s71O1S51Q4DQ1BQ5!#Ak$52g01ZdS53Q4k!t[$@Q1JQ!s{$54!sR$!s7$!sq$2O3!sI,!tQ&PO1S55!t&%6!sV,4}!sV%S57Q4EO4S58Q3rQ1mg01[PS59Q1=Q!s+@g01\=!$/_$5:g01\jS5;Q1=fUO2S5<Q5:O4S5=Q!s;$Q4uO2!s9$!s6&1vO2S5>!sw':!s=%fO!sL&S5?!sQ'f_O2S5@!tO1!sV'SO2S5A!sY&B!t:'qO2!sO3K!t#+CO4S5DO4S5E!sB&aO2S5F!u^7!sd&Q1z!se+G!s[&\O2S5H!t53M!sN+IO4S5J!sf'qO2S5K!u:9QO2S5L!s]&M!u:'sO2S5N!tW34S!t/+OO4O4O4Q24!wn=!u6+x!s]+P!tD&]O2S5Q!tZ3N!sN+RO4S5S!s=&^O2S5T!u59RO2S5U!s\&V!s;&ZO2S5W!u44v!t,&!u/$!sP%`O2S5X!u3>fTO2S5Y!t/&Z!s;&[O2S5[!sQ3L!u5+\O4S5]!uu'tO2S5^!t,9PO2S5_!s]&`!s;&YO2S5a!u64I!u6-O4S5bO4S5c!#3x5>Q!#3`+O2S5d!#3]1O7Q2_Q1DQ1CO1S5e!t/$CQ52O2S5f!#C,$5eg01]LS5gQ1ZQ4{O2Q5fO3dQ2_!#ni$^NS5hO2S5iQ!#n|&^nS5jQ52O1Q5h!sR&1DQ3ng01_nS5k!#UJ$5lO1S5mQ5;Q5lQ3pQ!s?$Q!~b$O4O2S5n!tR&mg01`ZS5o!s{&n!#o{$aKS5p!vy$=g01c8S5qQ1kQ1m!zJ=!wB7VO2S5r!wB&s!wt'!#8[&e!#8[$5tO2!#3C'>Q5`O4Q!yH,Z!s\1eQ2?fdfe!#9q'O2Q!x{%uO4S5v!tG&bO2S5w!tc1GQ5QQ!{^%xQ!}c,V!t/0!#:\$eO2S5yO!wt$z!y<4P!zD+{!}Z@PQ5TQ5?O4S5|Q!#58+BQ!{?4!#;5+eO1!v++!zB%}Q!#4j2=Q5HQ!#4/$~Q!{],MQ!}H4f0O2S60!t|%61!{?'fKQ5dfJQ24f9!#@A,2i2t1tpB012tQ4jQ4kQ4SQ4mO3Q4If0O5g01d@S62Q!#Bq&4pQ!|,$!{f4!#<EB!$49-5!#<Z0!s>+;!#;{'63!#<6364!s955!#<I%65O2O3S66Q53g01d\S67!#;~+3fO1S68!#;q+!sq$!#<I+!sA03!sA,4BQ1KQ!#XE%K!t0%9O4S6:!#<G$!wj1E!w|-J!z+-M!{534r!st%2S6;O2Q!#8E$S6<!yl&bO4S6=!#A&8>Q4xO1S6>!u{+2S6?!#487!#40'66O2S6@!#40&Q!#4'$5dO2Q6@O3dQ!#3s&Q5jQ66!#3n-!#3V4!uq$O4O2S6A!#3V&Q5o!s^%6A!su$!#3L%Q!#3G8vQ!}\,!}K160Q!|m6!{s/!{bBQ4R!#7t06B!{`$6?!{`6!{[,67Q4sQ!#Ky'69O3O3S6CQ6;g01eHS6DQ1=Q6C!x1-!#]&$sO2S6E!x<&!sU&fS6F!sv$B!sp$g01gVS6G!xd+6O5Q!|^1!x[$!x44!|^F>!|^:!s%%?O1S6H!|6%I!|I5J!s95K!|\'!{R&LQ53Q!|W,w!|4-J!#Er0!sA/I!#E]%6M!#E]$6N!|<7!s+5=!|64t!#Pz,2S6O!#9%-?O4Q5@Q5DO4Q5FQ!|L/!#=S7!|A1P!|ABLO2S6Q!|A26?O2Q6Q!|A4L!|ABN!|A+R!|A0LO1Q6R!|AF!s+5sQ!#81%!#<,/uO4!|k<!vz25y!zt&O2S6S!}-&S6T!vd%!|F'P!|FDuQ4mO3S6UQ6OQ!|6&U!|64uO2!x9/!sR$F!sc$!#U`$Q6G!x\1!|3'!#?t%iKS6VQ4SQ4IO2S6W!uA$!#h@-Q1ef;Q4QO2S6XO2S6Y!#dk%oS6Z!#h#/1ef:!te'!ss$[!uz%\Q!sO8H!sD%]Q6Z!#e]%6]O2Q6\g01k8S6^Q4Hf:O2O6!uk-TQ!s|'_Q6Gf:!s5%!#X<&6_Q6]O3e!s5'W!s5&!vp&!u[$3S6`g01loS6a!un'!sg,`Q6]!#X}$!#3M%i!#Xxvj!#Xz$!#Ug+ffefdf6fcf5fb!#Xx']!#Xz5!#Xx$^OOfSQ22fR!#Xx=lfmQ2wfoO1O3fQ!#Xx0!s5$S6b!#X{2n!#X{/n!t;$m!#X{~!#X{,6c!}RE!|z3!#4v/!#Fv6uO4S6dQ5wQ!}8C!#8d<!#WK-!#8g4!s>-4}!#8@+e!#8S4f!s95g!#8f&g!#8#$hg01n^S6i!#8k+!#W/-!si$!#8k+!sA0e!#8k&j!sD'!#X@&54!s?%kO4S6l!#9%5!v?%!#5376S!s2'!#>H&6Y!#>H/!vq-!#B45!#B7$wO1S6mO1S6n!us+2S6o!#5Z3!#8y0hO2S6p!#8y2PO2Q6p!#8y3h!#8yAl!#8y'q!#8y/hO1Q6q!#8yW!v60fWO2S6!#N]%6!zh41Iff!#N`$6!zr<M!#<_$!s~&!#=K32?feff!#Nj/IO4S6!{I$!#Nj&cO2S6!#Nj4!#MQ%6!xK/B!t/4A!#qh&6!#:b-zQ!#L[&!#NY<@!}$$S6{!#P{0!#[92!t:&2<!#t=%!#X/-!u'2s!#Po'6|!#Er,V!#OV;!#k7$!#z`-6}O1S6~!t60O4S70O4fLQ6ofKQ24f:!#<q<PQ4RO3Q6Yf0!#;|0oJS71Q6YQ4KQ14!#}z$72Q4CQ7!#<}'Q4D!s4-!}8$73O2S74O2S75!u/$!#}q0218S76g021XS77Q1ef<Q6~O2S78!|d4!s%~!s%XbO1O1S79!s,%:!#5@2!s$oS7;O1S7<!s2%=!#A7-S7>O2S7?!#@1&!#~V$Q77Q6XQ4gO!#wR$!#~_,76!#~\/2Q!sb+!#~Z&!sN'!sk&!t>1O2S7@!#~z'6YO2S7Ag0228S7BQ6XO1!#?A'!sn,A!t?1@!#@?+!sJ/74!sE475!s5&4jg023lS7CQ6Yg024XS7!z'%<Q73O3S7EO3S7Fg025CS7GQ6YQ73!#@v,7FQ7@!#@v/j!#@vvk!#@x$!#@v+gfffef6fdf5fc!#@v'^!#@x5!#@v$_OOfTQ22fS!#@v=mfnQ2wfpO1O3fR!#@v0!s5$S7H!#@v2o!#@v/o!t;$n!#@v~!#@v,7I!#5@/6vQ!#7W'!#7F16z!#5A878O2S7J!#<v3!#50:!#\/N!sG'!#q637K!}?5L!#@M%7L!#56$Mg0273S7NQ7C!#@25!si$2O3Q57Q73O4S7O!#?t6!v/O7?!u|;!#?t2>Q!#?d/7P!#8M3!#?d/7MO2S7!#Q_3oO2Q7!#Q_37M!#?d@!u^$O4O2S7!#Q_/!s^$7R!#?deXO2S7S!#?d$7T!#?d5g!#?d$7U!#?d:V!#<s/s!#?d5ffgO2S7V!#?g,RO4S7W!#n^'dO2S7!#n^1G!#>\'7Y!x;-Z!#?d8!t0$Z!#?d'!#?aEXQ5MO4S7[!#Ar0!#qd2!#?a+g!#?a2!#Af16s!#Af'7\!#?a,B!#@^;!#?a$=!#9~-]O1S7^!#?a1O4fMQ7PfLQ24f;!#?^87CQ7JQ7EO3Q7?!#?^%g027_Q2;ffO1Q7>Q!$;c$2AQ!$Bt0<!t=$!#;$%1Q77f0Q4!vo$_Q77!#:b%1ef=Q7^O2!#:i1S7`!sS$!#;E&g029N!#B,-g02:0S7aQ2i!s=/!$IK-<O2Q6}O3Q7]Q3TQ!sR%>!sR9!$6M+77!uA5@O2S7bO2S7c!u9&d!u90@Q4Ff!~#$!u=2!u:&f1Q2if!$/x,!#>H%2A!sg+!sA,7=O2S7eQ!$2b+!v0&f!vm1!tu5AO2S7g!tD&Q7_!v['S7h!#?a&c!sh+f0!sj&!tP%A!tP2Q!t=$!wI/!$:1-!v/$i!$:44@!ve,bf@!$9},!uW/!sG'!s9+!$I6$7jQ7gQ11g02:TQ3zQ4fO2S7k!$<T%3z!wx&W!s?$!$<j&!wT$l!$c3-S7m!sN&3zO2S7ng02;<S7og02;X!t#%f1!uL$000i2u2Ha!uX$uS7pQ7nQ7o!t6'!t'$q!#<c,uS7rg02<<S7sQ1efD!wf/t!xk&!sb$7t!s1,!x?$u!s4'!w5$F!x_4vO2!u</Q7s!wc,E!wc3!uP%w!#Ds%!s~%wO2Q7q!t4,!sd+G!sd9x!uV&y!tG1g02<mS7z!sf$v!w=%4g!}#$=NS7{!x,&4g!$`e$7|O1S7}!xC'x!#6:%4gg02=gS7~Q!t7&O2Q7y!yd%!t5&>DS80!sE'Q7lQ!$;V&!u40H!u4881!u4%82!xy%8!zj&2!t+,kS83Q!sN&Q2i!u$&2S84!zs&4g!t70I!t795!t7&6!w0%86!sl$!t7-?RS87Q!sN&Q7|!v%'~!t%,J!t%98!x-&W!v3-@8S89Q!sA'!st,!tw-K!st9:!sY%8:!st'!#7Q$@^S8;Q!sD&S8<eQ8<Q7zQ1efL!~R4!xL'7=!xL%8=O1S8>!s<&1e!%CP%!{W%8?!x[&7=Q7~Q8?!sk$O2Q77!s3,!t[+80!s;'!}q&!{]$8@!xd01efN!t0/A!sL&B!xT&B!s|&!sz'3Q!sI&Q2i!u'&2S8C!xO&7=!sz&O!sz/D!sz&E!x?&E!x?0Q87Q!sI&Q8=!x:,1efP!sl/F!sI%!x&,Q89Q!s<'!s_,!tM$Q!s_/G!sI&G!wm-Q8;Q!s?&S8HeQ8H!$rR'!$rU+!s%/2mQ2ng02BMS8I!%#l$!$~w6wQ2xO1S8JO1S8KO2S8LO3S8M!sX1t!s+$uQ1!$YU&O2S8N!sm&8JO2S8OO3Q2rO3O3Q!t>,!%%5%!t>1!s%$8KO1S8PO1S8QO1S8RO1S8SO2S8TQ2y!sm+r!ss,8T!t>'RO2S8UO3S8V!t:7!u%2>!s%~!s%;!%2hU!s$>S8WO1S8X!w=%Y!vl38SO1S8ZO1S8[O1S8\O2S8]O3g02C9S8^!#;w$CbS8!$Wx&!sq'`!vp'QO2S8aO3!w>-2o!w>'^!s+$!sb'7;!~k$2rO3S8b!sJ'O!sS98W!t7%c!u&08\O1S8dO1S8eO2S8fO3!s_'cQ8U!tU%O3Q2}!#Gz$!s$'!{:%!y$-!t;-!#57$g!se$!sE'a!s/'M!sQ'gQ2{O3S8h!ua0!sw,a!t$1g!v>'PO2S8iO3!zY'!v;+!z4+8h!z=1!|r'8[O2S8jO3S8kQ8i!uP4!$SL&!s=$!$SP'!}x$!s+&2Q11f4O2S8lf2!s5&6O2!%0W$!sI-5O2S8mf3!%0l+S8nO4S8o!$TEC!%+EYA!$R[%!#4C$p!$TP&8q!$l\`!$UG$!%,G&S8r!$my:8O6S8sO7O8S8t!%,oC!s=8g02DKS8u!tuU8pQ3I!%0\+O6S8v!tR,!s`>g02DoS8wQ!%2L+>!#8I'x!%-g&!#8\+yO3S8zQ3IQ!sZ$g02ERS8{!tR'!sh$3!|V$|O3Q3HO3S8}!td'8!v5Y!xjG!$X4'!x\g!u~%5!uk+~!xl'90!wMB~!tZ0!x{$91!ulZ!xvW4b!xv2!xsHQ!x/%3HQ4aO3!xK+!s=&4b!v0'?O2S92O3Q8~O3!xC+S93!uXD!%;]7!wiX8yQ3AQ8x!wY+4!}G;9O6S95!%:B=!s]9:O6!$_[DIQ8y!tP+6!%:5c8x!uK$y!{&4!$c@r!vV-7!uw;;O6!tQ/!yNE4aQ3EO3S98!v7$!|<,9!%:D$!s$'!${jE]i2v4__x!#Tq$vi2w4__x4!s4$wi2x4__x5!s4$xi2y4__x6!s4$!%I}$^!s+$_!s+$`i2z4__p!sb%z!#EvA!#IM,f4O2S9:f7!#H0&S9;Q8=g02F5S9<!s:'=!#K&+4!#K],!#K#&f7O2f5O2S9>!#G^'!#P@$9:Q2if4!#Oe/S9?Q7|Q!t+'!t%&2Af7!#VE%!#QZ%f8!s|%!sy'S9@!#Wz46O2S9Af;O2Q1Nf<!#Y4%!ts,3S9B!#>'$if7!u1/!uw'8O2S9C!$jz$!tW&Q3zf7O2S9Df8O3S9E!tN%!s+J!%<:0v!s+$w!s+$x!s+$y!%$q$!s+$!%<R%!s+$zf0Q1OfSQ2@O2!s0%!t}-!uM$AfSO3Q2i!#L$%!sG-S9!#LK$S9!#L0%7~Q!s9&!#RJ%9G!#C/$9H!#Q@$9GfSQ77Q!s6&fAf5f6f;f<fBfCfPOA!$i+$!v30@O2S9I!#RM/RQ!#RM5!x]%3e!$iI$i2{3H11!s3${i2|3H1!$i>$|i2}2H9!s2$}i2~2H8!s2$~i302H7pB2130i312H6!s2$1i322H5!s2$2i332H4!s2$3i342H3!s2$4i352H2!s2$5i362H!tG$36i376__sat!s6%7i38!s6%!sR%8i39!s6%!sn%9i3:!s6%!t2%:i3;2z!u-$3;!tt$sQ7dg02FRS9JQ7cQ4gQ7iQ!#^f&!%CZ0mQ2n!#IM3gQ2yO3S9KQ2r!#Eo%S9L!#H8,r!#Fk0!#F\&8OO3S9M!#FJ'S9N!#FI>3!%O\-S9O!#EiC!#:]s!#5z+PQ3M!#:B=NQ!#9Uf~!#9U9!#9>[98!sr'!sS@98!#AF1S9Q!#8XJ!#7x/!%J,8!#5G%!~K$Rf2!#5G$!$~6%!$$#,3S9S!#5G&2!#5G5!~%&!yN$T!#Z9$9T!#7F%S9U!#4{?!#4c%!#4W$C!#4+-!%$2$1f1fCO3fCf1f2f3O!}m$!%6o$!|C'O3O6Q76Q7e!se,g02G5S9W!s;-!${$4!{$%!z{,!#>=E!xq+!wG:!v/&!tV+f!#4E$aS9X!$u,'1Q!#md5Q3U!#5G+!w%,!#5L'012ef0!%$;%!w~&?!#mn7W!sl&S9Y!#lB$!#l{H!s]'!#lv5!#42,Q!#i}$B!#__$9Z!t~&!uk$9ZO2Q!#im1D!t#,!#ie=C!tM-!#9H$[!#dX%!t#%[O!#i`9E!s_2!#>S/!t7'kQ7mQ7pQ7rQ!#i\%!sb$F!sb7Q!#iP'!#jl-!tk2\!#?6'Q7~Q9\!tD&Q77!s3,!#d5-!s;&!#ih>!t02]!#f;$9^!|\&^!uO0Q83Q!sI&Q!#iS=!sz2_!sz&`!vv%9`!#d53!sI&!#iI;!sw2a!wj&!#d@/!s<'!#i?:!sj2b!sT%9b!#dK1!s?&S9ceQ9c!#i5+!se+!#hr1!zL$d!#hm/9d!z5&!w^$!s3'!w^0!s;%Q!#hb7!sx$e!|X&!#t-%9f!{00!wN$!sI%Q!#hR7!sj$g!sj&h!w>&h!w>5!sI%!#hM5!sg$i!sD%!w-2i!sZ3!tC$Q!sZ&j!sD%9j!vv3!s?%S9keQ9k!#h:=Q!#h548aO3S9l!s=08NQ8L!#gR'S9m!#fA58j!sJ$!#`/5j!#_=&ZO2S9n!#h;8!t6%YQ!#b7-`Q9n!#cf9!#cK:!#c;1eO1O1S9oO2!#c5-!s|'!#c5Lg!sZ$S9p!s='T!s/&9l!sI,8O!s}+!#i}5!su18a!#bwWd!u?%T!#bq5!u-1!tx,!#dM3!x8-!tK/!#eo-!yl$2rO3S9q!wg1NQ8j!#f''9n!tu38UO3S9rQ9K!w$2!z,98N!vv$Q9m!vR%8V!#i9<<!#>n$sQ2{!tO+!vO,]!#hR'!v3+!#FY-O!#F]-!#e3D!#bxZQ!#b,I!#\#&xQ3@!#\8%!#a4L!#^hD!#\Xr94!#[1G!#Y'&!%oVY8x!#BZ/S9t!#IKgy!#Zo1u!#[}Y97!u5G!%?_,!t6+!#[#V!#Zw$!#Zo$!#Zg$!#Z_/!#7x79;Q!#Yf1WO2Q!#YP,9?Q!#XX'9A!#X@&f6!$1G,6!#El,!#XN%!#Ea,7!sN%9CQ1Of8!%@>&!#X5xf0!#WV/WO2S9v!#:u%w!#4P$7~Q!s9&!#WQ&w!#?W%!$,S%9w!#WQ%!s6%!#WQ3>!#I,$!vR&!#WG4!#EL5!#WB&!s+${!s+$|!s+$}!s+$~pB213!#UD$!#V-$!#U|$!#Vb%!s+$!#W-$!#W@$!#WR$8!s+$9!s+$:p!#V$0Q!#U{I!#UW'9N!#U`<!#6'$LQ9M!#6%,S9y!#Vg29K!#:$,r!sR+!#6Q;!#Usr9P!#3xG!#Uv+z!#3{=M!#3NJ!#V[;!#V5C!~W:!#Ttj9R!#O6&f1O3S9{!#Tr$2Q!#T`%1Nf4Q3xO2Q!#T6MQ1WfCO2Q9V!#S}%@!#S}>9Y!~x/W!s6-Q!#RSC5h!#RSGn200212o000010211000!s'$i3<2b!|b%<!td$o!$E=%f8O6!%W$%!$Ga'!s?$O!$Xr$Q4O!s@0!%Th$1=!%z7%l!$VMvmflfkfj!$VM+!%JP$6fff5fe!$VM'`f_!$VQ3!$VM$aOOfVQ22fU!$VM=ofpQ2wfrO1O3fT!$VM0!s5$S9|Q!$VM1q!$VM/q!t;$p!$VM~!$VM,9}!$P;Na!$P1$9~!$P15h!$P1$:!$^P/!$P1-B!$MC-6!$P16gfhO!$ho-?O4S:1!$P-'eO2S:2!tc1G!$O%':3!$P-,=!$P-8hO2S:4!$P-NFQ5VO4S:5!$R<0T!$O182<f!|a$!$P--!$R017T!$R0':6!$P-,Z!$Q';!$P-$!$Lw,!t02O4O4fNQ7PfMQ24f<!zW-!#sD$oQ3m!%hS57V!%hJ'7V!%hJ-S:7!%m7&:7!%m7$Q3uQ3v!$i8&2G^S:8!x%0hfiO2S:9!%[,$::O2S:;Q4@Q4BQ!%hA+5Q15Q2PO1S:!$eW$:=!%7,%:=O2O3S:>O2S:?O2S:@!ux$GQ1DQ1FO1S:AQ3TQ:Ag02ILS:BQ1Zf>f0Q8K!y7&Fg02JLS:Cf>f0g02KPS:DQ8KQ4KQ1Bg02LMS:E!#3{+jO1O2S:F!vm%S:GO3O2Q23!t=&Hn010!s#$20100!t1%Q:Cf>g02M5S:I!uq&ifjO2S:JQ2]!$<8$:KO2O1S:Lg02NWS:MQ:!sx$NO3S:O!#`h'oS:P!%$h1Q::Q:?!xL$:Pg02P:S:QQ!vt$Q2u!%r;$:R!%fZ-:9!x3+::Q:RO2!#6\%!sD%J!sD$S:S!s7$GQ!vc'Q!v^%?!tH%f0O2S:T!vi-Q:Cf?Q:TQ!v`-Q!v[/k!v[%UO1S:V!v^%W!v^$!vV=?Q!vQ+jfkO2S:XQ!vI%Q:MQ!sq%YO3S:ZO2S:[!#d-'4=Q30Q1EO1S:\Q:NQ:\!uA=!ul$X!ul$O2S:]!uJ5]f0!tw9:[O3i3=1lpB013=!tF$TQ3UQ3T!t>/f!uI1]Q!u'%^!sy;!}9&2_!yU'!tw&:SO2S:_Q!y,%`O!#xa$FQ:OQ:`!x3&FQ:ZQ!&'K$:A!tE%f0O2!tO,@!vr,kflO2S:a!vr-!wt+l!wt%b!$Tk%3i3>1o!u]$>Q2_!vc$[O2Q:^f0!#?R%s!vu&>Q:_!vb$g02P]!s8&J!%vs1fh!|[%O1Q46O3S:c!yK$2Q8KQ:_f;!%LI&~O1Q5;!s`$!wd$dO2S:!$n^$!sD%g02RRS:fQ!sh$O2Q:dO3e!se$!~G$!vB%0Q8Kg02T;S:gQ4!|y$h!sM'=Q:L!sM&=Q:_Q:LO3eO<O6Q:Gg02Ub!}B$O6Q!%~2$:J!#4_%i!|J$!uu-!yd+!$qT$:;O2!}Q&S:jQ6G!}a+6!zK6=Q:j!z82!s9$!|\;i!wf%k!#49&l!|YB=!xe&:9!|P/k!xM%S:m!$rT%!td5@!td5@Q!t=;!sn$g02WQS:n!u{%!%B++:>O3S:oO3S:pg02X6S:q!sG$B!sA$!v5'g02Yg!tK&p!x~$lO5S:rQ!ts/!s5$Q:AeO3g02[YS:sQ3nQ1=Q10O2S:tg02\:S:ufnO1Q3!$ib$0!zX'S:vQ2~Q:tO1S:wg02]cS:xfnQ1\fiO1Q1cQ:SQ8KQ3rfG!y;$1!#62$3V!%vI/l!%vI-jO2S:yO1S:z!%vI1l!%vI5:y!#:\${!%vIElO!%vI&lO1!%vICl!tA'!%vI'!~&$O<Q:zQ2aQ:y!%vIK:yQ:y!sn&!u#$<O<fMO4Q:{Q3`fm!%vI-m!uS%!%vI,lO2S:|O!%vI0!s7$!v;%!v#&|O2S:}Q:|!%vI,:|!#T`$!sO%:}Q!%vI7mO2S:~O2S;!&53$!$cD+DO!%vO5D!tH0!s;,S;1fD!#Y/,!$a%,!sV&;!x-,!%vO3EO2!#Tt21!#k_9!$L_/kO2!#ga%!sB%O!#e|$;2!#gm8a!$KD%!#e[?!$S<'3j!u4$!t--9M!t-&!#hu9U!#ij%!t-+!#Uu+S;4!$LI8!s+$8lf5!$,2+f2Q!&V$/!sO/m!sO0!$LW,O4S;5!$,iq!$=@87O6S;!$@<B!$IK'7O1S;7O2S;8Q3IQ!&V/%CQ8xO3S;9!#dR`;9Q!&T}/;:Q8sO7O7S;;!#dU_!$Ha/8O2S;<!t2+=!#eW`w!u/$<Q8y!#ia$;!$/;&S;>!$0~c!$Gj'!$Mq$E!%}1&hO2O3S;?!$Ar%!$Mz'3kO2S;@!z`%A!tW+B!#g;Zu!#g;F!&V{+;CO7S;D!$2y`EQ3J!um'~!uN'rO2S;EO3S;!&[}&!w]HFQ;EO3!sw,!v`+1c!v`%G!zo+!#i7g!#]z6!#5P+h!&V8%!#hg$!#7W%2O2S;HO3S;I!#89';!$&'$S;Jf6O!sG$KQ9:!#<-'f5!#74+f6O3S;L!s{,eQ1ef3Q!&AB&5!y&$!uc%M!#~`&!#7M%!$lK$f6!&Cx$;NO2S;O!#8?%5Q1ef6!w?&P!sO$Q1eQ;P!#M?&f5!''-$;QO!$-'1!#j5W!#`I,!u@$3Q1WO3S;RQ!&ZQ-qO2S;SO2f3Q2]fsO1fqQ2?fp!s?%TQ1\fpO1f4f5f6fJfSO<!#a%+2q!s+$!&+D<:g02_SS;UQ:tQ!#A\$!&'L$2`4S;V!s<,Q2m!s3$vQ:wO3!%6}'o!#_Vvpfofnfm!#_V+lfkfjf6fif5fh!#_V'cfb!&$1&!#_\'!#_V$dOOfYQ22fX!#_V=rfsQ2wfuO1O3fW!#_V0!s5$S;W!#_V2t!#_V/t!t;$s!#_V~!#_V,;!%v>7!s+5:Q5H!#_S$;Y!#]b21Ifk!#_S$;Z!#_S:s!#^t'fO2S;[!t+4W!t+&\!t+3:X!#M%$;]O2S;^O2!#^@$;_!sx+hO2S;`!sx1GQ6wQ5ZO4S;a!#_n+!%2j4!#_n$kO2S;b!#_n+!#^61:U!%6U3!vA6PQ7XQ5=O4S;cQ!#aN'9~!%1@,!#`+3k!#^z1!uH&gO2S;d!wN:[!vH&eQ5wQ5BO4S;f!#`G+6s!%K;,!#`G6A!#`G?S;gfQQ7PfPQ24f?!%;zA5!s24!sD+!%<4-!s5-:<O1S;h!$n~,;i!$o=6!s$/S;j!%<H%;j!#6~$kg02`US;lg02aA!%q7+6HO1S;m!%<R+!t'$!%Uy8!tS$2O3Q:>O4S;n!%<j%!uv$!y5&!%ox06mO1S;o!tf+2S;p!vE$Q:Z!~k,S;q!%<$/;!yr$rO!%<$07PO2Q;r!%<$2;k!%<$@!tt$O4O2S;sO!%<$,!s^$;sO3dg02amS;tQ1!tb+f?Q!#S5$;^Q:oO3S;uQ8KQ:W!#Zk%5qQ3ng02cbS;vQ1FO2S;wQ3pQ!s4$g02dKS;x!zK7!z]8Q!z]&y!#3,5l!#3,%z!#3,96sO4Q!{_+;e!~j4a!#kT,B!|?-iO2S;{!tZ1G!}F'!~^,!#m?4!~^%lO2S;|!~^=b!~^I:2!#5?$!#55';\!#km,!~[4l!~[3!#4s1;Y!#4s&!~=,7T!#3U;!~=%B!~=@fR!xz&7!&kq&!#?~$}O3S;~fQQ24O5f0O!#9/&X!%B_%;qO2S<0f1g02e4S<1Q<0O1O;g02f`S<2Q:ufoO1!}Z$uQ:Vg02hUS<3Q;x!|`%;~!|9$O5O1g02i=S<4fo!sR$]Q8K!%l@%;u!w_,;]Q:RO2S<5O2S<6Q:]!sK6!#^J$;^O2!#h9$2Q<6Q:qQ;^!#[>&Q6G!sq'O6g02jkS<7Q11!vU+O1S<8Q<5!#9a%1eQ2@!ss&S<9g02kHS<:Q11Q<9Q<5Q:Q!#:0$Q:RO3O4O6O6f0O6Q62O7g02kdS<;!#f~$:X!#bu2i!#8>%!#bu%<<f<O5!#Dy&WQ:X!#DL':XQ2]g02mSS<=Q<<!#3w$!$I,%g02o?S<>Q1Z!#eG':a!#h2$1S<?Q40Q:bO1S<@f;Q62g0314S<A!sV&a!te3j!zH&!te'B!#d\%:gQ<@O1f=Q!#dC/Q:fQ!sJ$!#d>1:hO2S<CO:O7!&[y$!#g7$<?g032fS<D!st$O3O2g034NS<EQ1ZfAQ2?flfmO2S<F!th3k!#[?$!th+G!th&!&^\'2;!sH'S<Hf>!tw6G!tw/<CQ62O;Q3}!tm&A!v]&<F!#c?&<DQ<HO1O3Q<Fg036=S<I!sl%Q<HO3O4g037gS<JQ2?fmfnO2S<KQ1pQ3r!wy$39XS<LQ1EQ<D!tv0!#G'$!x6$O1f2Q3VO6!xg&1eQ<K!#m:%g03:8S<MQ2?fnfoO2S<N!t,+Q!t$8o!t$/S<Of3!t',e!t'$N!#K2$<O!$QN&!&\n%eQ2?fofpO2S<!#KV$S<Q!tR$;iS<!$+{%Q<QQ<QO3O!$>N$oO1S<S!w&$!s1$Tg03=NS<U!su&qf!sm$!#ws$S<W!u,<r!u,1XQ<Vg03?=S<!#E8$!#Qc%<!%M2$!&Sw%<[Q23!#Qb$!s-'<SO5S<\f3f2g03@cS<!#ci%Q<WQ<W!#HP$!#d`'<WQ<XO2S<^!s4$!%N}$S<_O3S<`Q1NQ7o!s+&7!wC$aO2S<bO2f1Q<]Q<`Q<bQ6D!ss,!tr%cQ<c!sv&1eQ3r!s=&dO2S<eQ!#3x%!s%%ef0!sD$pB012tS<f!tu%f1O6Q!#3o%eQ<cQ:QQ!vc$Q3r!#3o$Q<]Q7oQ<aQ62!s2&7oQ62Q62O4S<gO4S<hO4!z`$A>S<iQ<V!t&$^Q<\O4eO7g03BcS<j!u{%!sE$\O4Q!{2%rfsO2S<k!z'Bs!{,07!{,3k!{,&Q!{$%sftO2S<l!s{Bt!xy1mf8!{$3l!{$&m!{$7tfuO2S<n!w<&oO2Q!z{,oQ<o!z{$<SQ<TQ!zf+vfwO2S<p!s[&q!tk<w!tk1rQ<pQ!z,%Q!z$,qQ<q!z$3qQ<!t%$s!s4$p!#@I$3S<tQ!yg-t!yg1q!t]&uQ<u!s]&!y\%v!y\,<f!t>%!yI/vQ<u!yI$p!yI1!y#$Q<i!so$qQ<s!xz'Q<j!tp%!uE%O4!uC$!u5-2?fwfxO2S<w!tb&xQ<xO3S<y!u]1w!#C[$<zQ<zO3S<{Q!|C%|O2!zn$]Q<yQ<|!wx&<xO!vV$!sM$!s:'zO2Q<g!ty$62!{#$DLS<}Q<w!$+V2<xQ<z!$+F&<~Q2mg03F2S=0g03GYQ!#34'!tb$=1!#342!&sB$=0O1O3S=2O3S=3eQ=3g03I@S=4Q!&oC7xfyO2S=5!v#%=6Q1eQ=5!$,z/=7fMfMQ=6!yU3y!yU'S=8Q=5Q<\Q=2f1f0fAQ3VO<Q27Q=7fMQ:CfMQ:IQ=6O1Q=8O3O3!wZ6yfzO2S=!$&E$S=:Q=:O3S=;!sN0=9!uv&<Q=<O3S==!wZ%=>!wZ+=;Q=>!wF&=:!wZ%!sM$!s:'<!wZ1Q<}Q=9!v=3=:Q=<!uy&Q!vm%?eQ=?Q!vh;zf{O2S=@!u5&A!t|$@!vh1Bf_fOQ=A!vh3{!vh,CQ=@!vh&3f0fI!vh,Bf_Q:CfO!vh$AO1Q=CO3O3g03JnS=DQ1ZfPfP!$$5+{f|O2S=E!#4f$1S=F!tE3|!tE,GfCO6!&^]&Q:CfPQ=FQ=G!wr$!t'%afQ!t',|f}O2S=H!t'+I!t'3}!t',JfJ!t'+aQ:CfQQ=IQ=J!t'$:CfR!s~,}f~O2S=!#>r%1!s{3~!#4`'3Q1F!x?$Ff0O2S=!#ce$Ff0Q:CfS!sw,~p+01@O2S=M!sz9!sF%!s}+O3Q:s!#`V$p+01EO!#{M,!sY%!s~$!s\$p+01A!$;N%S=NO2S=OQ8SO4S=PQ:wQ:x!si$Q1\!t3&Q1cQ=NQ8SQ2@f]!#y`&!sd$Q!#{k1p+01C!#{n,!t:&S=RO1S=S!#{q0!sS+!#{t1=RO!zx$T!#{tD!si'3^!sv,!#{zB!sM$!tM-!#|$&!se'2O<Q=SQ2aQ=R!#|'K=RQ=R!}a'R!#|'%cO4Q=TQ3`p+01D!#|-,!s6&!#|10!tN%2S=U!#|41!s7$!vV%!v?&UO2S=VQ=U!#|4,=U!#|4-=V!#|47!tG%2O!&sZ2Z!#|16!&tv0!s;,S=Wf!&ty,f!#bC,!tL'!$uz+!#|13[O!#|1<!#yr,!#xrD!#v8D!#uXD!#txD!#siD!#rup4^O3S=X!#rjM=X!s[$Q3JQ!#rT~!#rT3!#qq$;LQ;MQ!#pl2!~|%Y!#SF'=Y!%3k$!#pbs!#pU0p+01HO2S=!zd$[f3!|z&JO1!sA$!#5Y%G!sN&!#59%G!#pg'`fi!#pgPQ!#pb&p!#6t$O2O6Q!#p`&!s:&!#pc%=P!#pc/p+01F!#pfu!uV+F!tM$!~O$!#pr'p+01Cp+01Bp+01Af6p+01@f5f~!#p~'yfxfwfvfuftfsfrfqfp!#p~%zOOfoQ22fn!#p~<p+01Ip+01J!#7C%LO1O3fm!#q/0m!&tx5p+0!'Q0$!#q/&!s7%2f!x$$J!#q5~!#q5+!#a}6!s+5!%zt&rO2S=\!#e5$=]!#e54!w/$!#D#%^!#q?:!sy1lO2S=!&hP%=`!#d}'|O2S=a!tT9!t,$b!sY&c!#d~3!{W$A!tY$O2S=d!}Q&eO2S=f!#e1-;`!sj&gO4S=h!tJ+~O2S=i!tJ1!&o`&yO2S=j!t`3jO2S=k!st&lO4S=mQ!&oX:nO2S=n!sR&o!u44A!~3&!u2$p!#g7;!#AL-BO1O2S=q!#gIH!tT%zO2S=r!tj3kO2S=s!tj&t!v/+{O2S=u!uE9oO2S=v!sY&w!s;&wO2S=x!u&:<!u&-y!u&-S=z!se&}O2S={!u57!tD'qO2S=|!tD&}!s;&xO2S=~!sQ,;{!sG%>0O4S>1Q!&ok:mO2S>!tV%S>3!s;&vO2S>4!u99!#i^$W!#tu@>5fgQ;pffQ24f2!#tuP!#t~1!#tu45Q55O1S>6O1S>7!#rm%1S>8!s1'!s$;S>9!#tx%>9O2O3S>:Q;lg03L[!#tP%!#tk-!sv$!&|G/!t@%;!sI&>;!sj%<!$W8&W!$V{%1!':h$>=O4S>>!#u/%!v0$!{P&!&1},!#u#/>?!vO$Q:Cf2!#J;%=dQ2]!%g,$>@O2S>AO1g03MGQ=yO1O3S>B!#uS,>C!#uS/>:O2S>D!#uS1;pO2Q>D!#uS2>:!#uS@!u@$O4O2S>E!#uS-!s^$>EO3dQ!#uN02!#oR%=f!$I]+>=O3S>FO3S>GQ8SQ:DQ8S!#m^%=y!y^$>B!#ul%!#u\,Q!#uWM!{#$sO2S>!$%h%>IQ!#3n1!#7R$CQ1pO2!#7O9>3O4Q!}=+!|t'!#6g2Bp!#I;%>!$O_%>!&fa$>0O!#us'p!#OA%>L!ty1GQ=rQ!#3n$!#6'&!#3I&!#5h5!t3$M!#5hGC!yb%N!#5hH=uQ=`O4Q!#9f'=cQ!#3N-!#4l4!t-&O!#v9-!#9$1=]Q=jQ=l!#v9-=oQ!#5l:!#3Y$X!#v9@h!#|5&pQ;}O3S>Pfg!#v-:>!vM$Qg03NjQ1Zf2!|V$!#oC/p!#Rz&B!t?%!sE,=qO1Q45O3O3S>R!z^$4Q>GQ=yf!|m$!$Vy1!{x$SO2S>T!#q@%8SO2g03P_!s\$eQ>A!#v:%>G!xH,=e!$:y$>UO2S>VQ=f!sK6!|#&fO2!%8u%Q>VQ:q!|a$B!|[$Q6G!sq'O6!#c&&=Q<8Q>U!#3F%1eQ2!%D8$O2S>W!#c9%>WQ>UQ:Q!v8$!sE$!#vM%S>Xg03R!s?'8SQ=QO4O5O<Q<1Q>QO1O;Q<2!#Fo%FO1!~6$GQ=yQ!#yg$>5fgQ>Pff!#yg%Q<4!sP$!sK$fQ8SQ>X!#wZ'Q!#wU$!wg$>RfC!#w7-=d!#Jo+dQ2]Q<=Q>!+,7$!#w2&Q!#w,$3Q:IQ>KO1S>YQ43Q>OO1S>ZfEQ62Q!#vx$3Q>J!xq6A!{8+!xq/>N!xq-[!xq&:gQ>ZO1fDQ>TQ1!#u=/!sJ$O2Q>S!#w6,gQ44!|9%\!#w;03Q>YQ<D!st$O3O2Q!#w1$4!#3[%Cp!#Td$S>]!u#6Bp!#VK&O!'Vk3!~^%!sC'!u6'^!u6&43!}}0!sM&S>_fE!uH6^!uH/>\!#w_14!#:=%>]Q>@!#]F&>_O1O3Q>]Q<I!sg%Q>_O3!#oI&!tC$p+01EO2S>`Q1pQ2@!#le0!tp1E!v\%a!x`%!#w\5>`!#6t%b!#oX&p!#Ls&FO2S>c!t2E!$ku$!t/&S>d!#wc3>c!#R%$>d!#oa5p!#N7&G!#_G&>e!#od->eQ>e!#od5p+01Hp+01IO2S>f!sa&g!tw?I!v'%h!tz,iQ>fQ<YQ<[Q!#k/4!#w=$>j!#p60>gQ>g!#p61>gQ>iO2S>k!s4$!&`g$O3S>l!#p6,!s3$!#p6+>g!u%&mQ>m!s]'e!w1$!s=$nO2S>o!#vw42@!#vw'>p!t\%!#pT,>oQ>mQ:QQ!v0$Q2@!#pT3>f!s[$kQ>j!#pT'!u6$!s@$j!z$/!#QM$O2S>q!xtEJ!xt/!#vT3>q!#sB$!yz-Jp+01KO2S>r!t+EK!yz1s!#v]3>r!yz&s!yz:Kp+01L!yz+t!yz0tQ>t!yz:Mp+01NO2S>u!sa&v!tw?N!tw1wQ>uQ!yY4vQ>v!yY3vQ>wO2S>x!s4$u!yY+y!yY/y!yY1v!t`&zQ>z!s]&!yN%{!yN,>p!t>%!y;/{Q>z!y;$u!y;;u!s[$x!y;0vQ!uE'!#vi6!us$p+01OO2S>|!#p+$>}Q>}O3S>~!uc1|!#U:$?0Q?0O3S?1!#r;$?2!#r;'>~Q?!x2'>}!#r;$!sM$!s:&?0!#r;4>|!#qh2>}Q?0!#r;/?3eQ?3!#r;:!u6$p+01PO2S?4!#}H$1eQ?4!#r>/?5fcf@!s?&!wI$?6!xz6P!xz'S?7Q?4Q>j!#v6&E!#rL'?5fc!$s='?6O1Q?7!#v68!sx$p+01QO2S?8!w#%?9Q?9O3S?:!sT0?8!w#&;Q?;O3S?<!w#&=!w#+?:Q?=!vk'9!w#&<!w#-;!w#5?8!vT3?9Q?;!w#1>eQ?>!w#?Qp+01RO2S??!w#,?!w#1@fufB!s?&!w#%A!w#6R!w#,BQ??!w#&3!w#1@fuQ:CfB!w#$AO1Q?B!#uC,ffC!#sJ'!sy$p+01S!#3,%O1S?C!tF6S!tF,DfE!#uI'fQ:CfCQ?CQ?D!t1-wfD!t10Sp+01T!t1-!#3N6T!t1,F!t1-wQ:CfDQ?EQ?F!#vT&E!t+0Tp+01U!t++!t%6U!#4Q'3Q1FQ!#vP0F!ss0Up+01V!ss?V!ss,!#e~-[!#e~y\!t'$p+0!t5%Y!#e~/Xp+01W!td$!#e~$Uf5!v1$!#f%&p!~='Np!#8$&Lp!#8j&Jp!#;9&Hp!#g8'!#fG$p!~'$!s`$EQ22p+01D!#fP@^p+01_!#fP%aO1O3p+01C!#fS/!s81!#fV0`!#fV2`!tV'_!#fV~!#fVYp!#m3%5:O4S?G!#V&8W!#V&>!sv5BO2S?!#V}%?IO4S?J!sC,RO2S?K!tZ<FO2S?!'U'%?M!#Vv8!vt$WO2S?N!#3h%OO2S?P!#Uo-=!#a7%?Q!#W20TO2S?R!tM1G!sE,!so$!'%^,>!tY'T!#WP-!u,5DO2S?!'T{%?V!#Wn;WO2!#WkG!+/O$!#dN,?W!#fUBp!#;A&X!tm6AO2S?!'Ua%?Z!v-/QO2S?[!uN<EO2S?!#ld%?]!s>,MO2S?^!u9:<!u97!sb,SO2S?_!uA7!tG-G!zR+`!s;,NO2S?!'V\,=i!sJ&b!#Ya-!ss5CO2S?c!sR&d!s>,LO2S?e!u<9!#Z4$l!#Z4=S?fO4f|Q>?f{Q24f1!&qZM!#fO0!s>83j!#9:$g!#dO$S?!$\f,!s9'!$\l3S?!$\\&?!$\\$?k!'E5/!#f`-?!$\M0!sA0h!sA,4BQ3k!#fZ%3k!s{%lO4S?m!'EH;?JQ!~A+!}{5?N!#g&,5Q!'Gd$!u3%nO2O2S?oO2Q!}o&?RQ!{b'!w5&!sn&!sh-!+gt,?pO2S?q!wW2!&rn1?kO2S?!$]l2>?O2Q?!$]l3?!$]lA!u}$O4O2S?!$]l/!s^$?s!&rndp!#S/$!z|&t!vl3!#7H$X!#7H>?dO4Q!}$+?`Q60Q?b!}K1UO2S?!#rF1GQ?XQ!#35$!x<+!#xH3!#52'X!#52%S?vO2S?w!#58@X!|]4!#55;?[Q?IO4!yi0?a!t':<!t'7Q!#8@1?GQ?SQ!#7z$!#3<&?VQ!#5#:!~i%m!#ew@}Q?qf|!#rO/!'3L3?P!#lz+?lO3O3S?xQ?o!#d&%?x!|3-O!$}\$?yO2S?z!sK9!#dO$?PO2!$x,%Q?zQ6F!t6$B!t0$Q6G!sq'!#dO1?y!}B'eQ2@!sf&S?{!#Pw%?{Q?yQ:QQ?N!sE&!#dO%!&tt%3T<S?|!su,<8!zK$!+<j%p!#E5$Q3hO2S?}!y;$ep!#?0$!vc'S?~!u+'2@!#Ji$1eQ!sS$!sP%!uI'n!#Uh+=!#Ad$Q<8O2S@!$:P'!&-K1!%_N-!$2pD!$~b%!%%{'!$3b&8yO3S@1Q!%%~%@2!$3?%I!s^:~!sP+3!%#D%?nO2!&Kb'!$3_F!uF&!#Or'!$}\$0!ve%@4!ve%f!&Rb-@!$}o&S@6!ve/!sS$f1!sC+7!t[&!$35-f0!#3@%\!#=F'!$2+$O8!tQ$!#BV4Q?~!#Jo&2Q?oO3S@8eQ@8!%\0/!sU+W!xb&!#o@,S@9!sg,1!%\P%p+01]!#K;y^!t'$p!#KE'!#K;/!#KN$!tq$!#K;$W!#K;$V!#K;-Qp!#Tk&!#KEF!#K;+R!#K;$G!#K;%F!#K;@`p+01a!#K;%c!#K;&E!#K;3E!#K;9b!#K;2b!tV'!+Xg~!+Xg1!#7d5!s+5!#:t,!'4d&S@:!#:t8Y!#:t1S@;O2S@<!#:z-V!#8,-?GQ60Q?T!#:z0VO2S@!tU2G!#9M'5!#@8<!#:z'Y!#I-'S@>!#:w@Y!#:wMK!#=14?S!t':<!t'7Q!#=I1?t!#=I+!#:w']!#;t;!#:w$n!#:w@~Q?qf}Q24f3!%]c5!#8R1!vP$Q@9O2S@?Q?vQ!#7K$!+:o>!#7H?!&[R$C!%6v+!#7<$@!&[`43C!&UO$@AQ3C!#6tI!#6k+!u-%3]O!&R>&!+fW%@!'nR&!#67$!#61$YO1!#6#7@?O2Q?w!%jp2!t%$!#5a$!%m5,S@C!#5\3^!#5\y_p!#5a0!#5\/!#Z1,!#5\$X!#5\$W!#5\-Rp!#5aN!#5\+S!#5\$H!#5\%G!#5\@ap+01b!#5\%d!#5\&F!#5\3F!#5\9c!#5\2c!tV'b!#5\~!#5\`!+00'@D!#5\8Z!#IR3S@E!#5Y-]!~g/!#J@4!#<|$Y!zA&!$Q6,S@FO!%lP,?Z!#650WO2S@G!u-1G!#4c'!#65+`Q60!#4c9;!t@$!#5hM_!#7w4?!%2/9!#5h$!t'3Q!#871@:!#87+!#5h'M!#6e;!#5h$o!#5h?p+01@Q?qf~Q24f4!#5kD1IQ@!$6,$S@HQ@;!#5ka!%MC$@@!%EZ&!s~$IO3S@J!#5k+!%Mh%EQ!s@%KQ8y!#5kS1IQ3]!z;&eQ1If0!t;&!'-z,!#5p0Z!#5p:HO2Q@<!#5p11IQ@F!#mS$!#5^0_!#5^y`p!#5c0!#5^/!#hn,!#5^$Y!#5^$X!#5^-Sp!#5cN!#5^+T!#5^$I!#5^%H!#5^@bp+01c!#5^%e!#5^&G!#5^3G!#5^9d!#5^2d!tV'c!%B8~!%B8,@M!#5aM?e!#5W%N!'vo-?M!~+/!#DQ4!#5,$Z!#5,%[!#5,-O!#5,/IO4S@P!#50-XO2S@Q!tU1G!#4''!#50+!#j,0!#@j%OO!#f=C[!#3<1S@R!#5K>R!#7i4?!+48;!t-7Q!#7M1@D!#7M+!#5K'`!#6H;!#5K$p!#5K=S@S!#5N$AQ?qp+01@Q24f5!#5Q5!zE'Q@O!zC+S@Tg03TYS@U!#yP;!}/$\O2S@!%&Z%@WQ1eQ@!%{R$S@X!#yV&@Yfof6!s\'f!x^$Z!$885Z!{B$!%0L'@[fk!,<Z$f;f8!$`22!&7q;y!%`E5!&f@72Q11f3O2S@\O4S@]!+ZOv8zQ3J!&76+Q3N!&dnE!%`j9R!%XGGAQ@I!$d[$@!&|R'7g03VQ!sb7O5!+sDI!$dp-!$dd:!$@U$e!&dS-S@^f1O2f!$jk%2hf5!$2d+1ef!#\^%@_Q2Af3!#\-&!#:^&!s=%!#^h$S@`!}|&7oO2!$dx?!&7s0!#]y0\O!tA'aQ@`!t:-1eQ@a!#]_%]!tW'3!%,2$3Y!s<$f2!sk,f1!&8c&!uN%!t9&@ZQ2]Q2wQ9oO1O1S@bO2Q@WO2!|n$XQ@Z!u9+eg03W5S@cQ@Y!s^&<=Q@[O1O1O3eO9!#8W%[f6!#8W$!|,$Q1!+oZ$S@dei3?2HjpB013!,&0$!wS$@TQ@d!#8n-!#~f+_Q@M!#5#6!#46-N!#7[0IQ@O!#>-%S@e!#FA-!#8:%@PO4Q@QQ!#6-&@SO4S@f!#4$<!$Xb?!s5D!#q?1rO1S@gO1S@!%Na-@!%NaD@!#q'&@!#q'$@kg03XdS@lg03YPS@m!$XT&!+7%,@!#q501J!+8[$@n!sI-!#q=,14!+AX$@oQ?!sI$!s/$!t=%pO4S@q!#qE%!vM'3TQ1=g03ZBS@rQ1<Q@eQ1qO3S@sQ22Q2G!%yW,000S@t!#8#6!#pG/@!|I$uO!#pG0?qO2Q@u!#pG2@!#pGA!u#$O4O2S@vO!#pG,!s^$@vO3dg03ZoS@w!yg$!#pIQ?^!#?:%x!zA3!#>n$\!#3]-y!zS+z!zS/`!#<H-!#N\4!#9y%Q@y!#?U/dO!#M\/YO2S@!%N[3!#>2&!#?R+t!#?R6y!#?RD\!#MtMu!#B34!$&i+!#?O6!t'3Q!#Al1@N!#Al+!#?O'G!#@L;!#?O$q!#MtCB!#Jl$AQ24f6!#p\3W!{A%Q@s!$Wz%?qQ4lQ@!#K0$p!$5r$!s?';}O3!&&$/1Q@tg03\\S@|Q@sQ?pQ21Q2FQ3rQ@oQ@!'x;$1Q21!#n5'2FO2O9O4Q62Q@sQ3TQ2_Q3T!#[g$}!{X&!|r&z!|r$f0O3!&3p%!sA+!z?2!$oJ,!#Lq'!s`'!#Lw'c!#Lwyd!t'$p!#K1&a!#Lw/!#M<,!#Lw$]!#Lw$\!#Lw-!$6j$p!$8w&Tp!#M3?!#Lw+X!#Lw$M!#Lw%L!#Lw@fp+01g!#Lw%i!#Lw&K!#Lw3K!#Lw9h!#EZ,~!#;I%h!tY'g!#[Z~!#[ZW?X!#4c$A0!#4c8_!#4c,A1!#4c&A2!#4c,@:!#4'-ZO2SA3!t54!&Ip%A4!#5%8^QA1!#5%/M!#5%0\O2SA5!s|1GQ@GQ?G!#5%-!#><1!#5%$A1!#5%D_!#5%L@QQ?tO4Q!#6`'@x!#j2,!#5%6!t'3!uM,[O2SA6!w`:!'vN%A7Q@=!#8h$!#5G'@D!$#F,!#5G6t!#5GCE!#5%$f1!#=06p!$?Z&!+IX-4i3@2KXpB113@f1!#3p>]!#3p8SA8Q3UO3!#|J&pO2SA9!#[A&p!,-C&qO2SA:O3SA;dSA<QA;!'%8%A!|y%!+d/$3^MSA=!,-w-!tN,`!tN2SA>!zv%?f0O2SA@!tU$!|;$pf1Q1pf0!&9g$3TQ!sz+!{K$!sd%A!u,%!&G>$A?!tT+QA=!#]8&AB!sz/0Q77QA>!&{L$ACQ7BQA>O1SAD!t6/A!#`1%AE!t-%!#KN+!t''1!t~%F!sF&GQ11f2f1O3SAG!#3>$SAH!s>&1f0O3SAI!sd,2f!}m$J!sd$SAK!$$Y%AK!sX&3f2O3SAL!s>%g03^j!#Qg%1n20!y$'1!y%$00!%;Z$9i3A1npB013ASAM!u&&AHpB1129!y3$ASAN!ux%!wW+b!wW2!&fn$AOQ1p!uD%P!xt&!s9$O3SAQQ7s!sf,c!#45-R!vT&S!&\h%OQ1WQASO!'-=1!sb'e!x{4T!tM&UO!',B1z!s\,d!t@/V!u',!'$I+ATQ1!'$?,!s|&O2QAUO!'$7/!s@&!'$73!t9'f!t9/!$F7$SA!+7S$SAYO2Q2iQAY!t+&!s}'3Q!sI&!'$J3!s}'g!s}/!#l@$SA[!s}&\!vW%A\!$m~%!s}'7Q!sI&!'$]0!sz'h!sz/!#f#$SA^!wN&!'$p/!s<'!'$p/!sm'i!sm/_!sm&`!sW%A`!'%'1!s?&SAaeQAaQ!#Y85!&:S$MQ;3!'#j-8i!&j6+8OO3SAbO3SAc!#Ye,{!'A_,Ad!x'$!#Yj'SAe!#Ym'!#YSE!s=9!&y-J!#jf-!'[U'8x!'V&%SAf!#XY&!'[JD!&6XD@I!#Zm&!&jWY!t1@yQ!,7I/Ag!,O]$Ah!v$I!&lp$!&6X'O8SAi!%@tP!y8,!&v4+IQ@!%V=$!}i+f3!,ci$SA!'03+!#6^%Q1p!#Ca$1!&38+!sP$kQ3!,]>+3Q1S!s`'SA!+#y/!#Zv4f0!|U0k!{f/m!{f&n!{f%77Q!s1&SAo!sS$f6f8p+01M!#ZQ+GQ11p+01j!tS$ep!&t9=2s!s+$ei3B!'KE$!&k7$B!sk,c!sk$g03_JSAp!s>$0!#4F$2JO3SAq!vd&!%BJ$fO!,`0$!%N{A!sg&!sY+!%ND-f!uo%r!,y_$Q2`O<!%Ps2f!%Ps1dO2SAsO1SAtO!%Ps3!,E46AsO2O3SAu!%PsH!,E7'!tn'!%PsE!uU/ArO<QAtQ2aQAsO!%PdJAsQAs!v9&!u#$<O<p+01GO4SAvQAu!%Pj%g!%Pj1g!v_%w!%Pm2fO2SAxO2SAy!%Pp/AxO!%Pp0!sK%zQAx!%Pp,Ax!%Pp-Az!%Pp'SA{!%Ps2gO2SA|O2SA}Q!'DF$!#8?%SA~!#=$&^!#=$:j!{e-B!#Av%B!'n9%B!%J^1SB3Q7z!#8S'B4!#<o+B1!#<o/!sh&O2QB2!#<o+SB5Q80!sC'SB6!#<u/Ao!#<M%o!#<M/SB7Q83!}>+B8!#<S;!$St,SB!%a<%B:!s]&;!#<S$B;!#<S/SB<Q87Q!sL+=!#<Y8!$I3,SB>!t$&?!#<Y2SB@Q89Q!s?&SBA!#<_8!$6/,SB!%F2%BC!ss%BC!ss,D!#<b%!sB&SBEeSBFQBE!&R1G9!&QW,!#<i';!';B-!s;%TQAbO3Q!#<`2!&Pf7!'v#$!'Vl'BGf1Q8nO4!#=#~!$%$+1!#nL%!#=23!'l6$x!'l6,!#<;C!&QiO!&QNCH!&Q;0~O3SB!'ve&!&Q;YBH!&Q;/!&Q8%!uNC4]!#?y_@!-#9Q!#?b?x!#@m~!#@m,!',w+BI!#BPD!&P7-BJ!'m3J!#A?%!&Ui'BK!'8zi!%[;?!#Ai/^!#3/%L!#Al+5!#uc$!#Ai'!&OA$6Q!&O&&;Jf7!~4$3w!#=<'f3!#4+-Mf6O3SB!$y6%f6!#OV$BOQ;O!s9,!#56'!s+D!&MuR8!t'$SBP!%\F1!-L\%BQ!#7'-2!,rs-B!#Q-%B!#Q-$SBTf8Q77Q!s6+U!sX%2]p+022O1f6f9f:f;f=p+01RO=!#CD-!sM&1!#B+%!#CI$!'8b?2!sJ%!'8h$;!#Ca,!%]D&4QAqQ4=Q!->t%!xJ%!,x&~1M!,ws4p+02M!,wv2!#h+&2OQ2>Q!-LUV!#V]+2:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!-M5$G!s+$!#We$I!s+$J!s+$K!s+$!-J3$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!#FI'!#{9$HQA|!${G$!#k+&l!#k+ym!t'$p+01k!#BG%!#k+,ip+0!wg$1g!#k+$f!#k+$e!#k+-!$9g2p!${N5p!${E'!#k++a!#k+$V!#k+%U!#k+@o!|9&wf:!#k%&T!#k%3T!#k%821!$8z121!tS&20!#j~~!#j~W@!$w{%B!$v`0A^O2SBW!#jd,!#fv+!%aU%BX!#gP-cO2SBY!t+4G!sR&Z!#ju8gQA]!#ju'SB[O2QA7!#hQ0eO2SB\!t#1!$yT,`O2SB]!tl-!&R+%B^O!$yT6?u!sE&_!#kO6]!tU%`!#kR@h!#6l$a!#kUH!tx+aO2SBb!tY-K!tY&c!ue/bO2SBd!vf4=!sR&e!sP,!wh$f!tw:<!tw-g!#lI7dO2SBh!u&7:Q@!&N2%Bi!sV,_O2SBjQA0O!$xf6?R!sX&k!sX,]O2SBl!to9!#lt$}!#:\+!ty%m!#lw5N!}h&MQ24f!%\J-BnO!-Z&$mi3C2IHpB113!-3i$!-X[~!-X[$!-XH6p+02L!#9Q;N!#6Qh26!#4W'f[f\!-=<$!-e=$!-d8$!#3Aa!#;C~!#;C~!#;CUQ2J!#;D%xO1O3g03`5!#8%%k!#;Fy!#;A,p!#h6$!#;F,!#;A$p+01f!#;F$e!#;F$d!#;F-!#;AKp+01V!#;F+`!#;F$U!|\&T!#;F@!t{$o!vB'!#;G$S!#;G3S!#;G90!#;G20!tT'o!#;G6SBo!#;J~!#;J:!#54&!#;9&[O2SBp!#;9,BcO4Q!#73'Be!#:b8fQAZ!#:b,qO2QA!#6j$!#6]2GQ!#6?'!#:7&!#6-&!#9~0Z!sq%r!#9~@!#_K$Bs!#9~HB]QB^O4Q!#9y'B_Q!#7D:!#95$!t-&t!#95-!#=y1BZQBfQA7!#8b-BXQ!$%@+!#8D6|!#8D2u!#8D5!$/4/A!#8D-vg03aaSBwQ1!}Sf!#AaMBj!y0&!uH-B!$h@$!yH+V!#<Q-iO2SBx!sm4l!#;q%y!yf9mQBB!$,A-B_!#=O0kO!'OI4!sB'fO2SBzQBZ!#A37A6!tH&{!z36BBO!$,\C!&Vq$!#A,PgO2SB|QBi!u:/hO2SB}!tn45!tn&~!|I-!zX7!tV3!t#,jO2SC0!x-:f!t,%C1QB\QBe!#@W7A3!sK&2!{R-!{+6p!&-V$!{//!{+6T!{+&SQ24fH!$D1,!#8_'!#8Z,!v7$!#8_/!#8Z$p+01e!#8_$d!#8_$c!#8_-!#8ZKp+01U!#8_+_!#8_$!tq0!#8_,SC3!#8b1mp+01n!#8b0R!#8b3R!$9-9o!$_#2o!tW'!,287SC4!#8blQBqQ!#36S!#3,QC1!~w1?!~w1iO4Q!{X+B~!~Y9lQB>!#9A+C5O2QBk!{G$!{:3G!{%,!~E'C2!~47>!~4Em!~4M!#3b&B|!u@'{!|5<!}a%!t'3Q!#5g1ByQBhQB_!#98/V!#<d+!}2;C!}2DS!{?&RQ24fG!}27!},-p!$,f$!}2-!},%p+01dQC!}+&!s,$b!}3/!}-Lp+01T!}3,^!}3%!tr0!#Bl<lp+01m!}01Q!}04Q!}0:n!}03n!tT'!,V:GSC6!}0UQBr!}$L!|wR!#;~1B:!|w1!z]3!|w8kQB!%5L+SC7O2QBX!z]75G!z],!#C:'!,vE5!sv$O2SC8!|zAl!|zN!~?&B!,<D&C2!{}<!|z%!&xN3!#<Q1B~QBYQBk!|z0iQ!#W;-!|z8B!|zDR!{-&QQ24fF!|z7!|u-p+01f!|z0!|u%p+01cQC7p+01bQC!%$M$!|{/!|vLp+01S!|{,]!|{%!ts0!|{=kp+01l!|{1P!|{4P!|{:m!|{3m!tT'!-:47SC9!|~5:!|~MQBp!|vC!|mS!#::0AnO2SC;!|p/!zS3!|p8jQAm!|p-<O2QBc!zS75G!zS,!|p+i!|p6Am!sq%=!|pAk!|pN!~8&!#b='BV!{s<!|p%!'5u3!#3p'!sg&{QBdQ!#dH$!|p+ZQ!#c#-!|p8A!|pDQ!z{&PQ24fE!|p7!|k-p!$DD$!|p-!$WD,QC!uA$aQC!#do$QC;!|q,!|lLp+01R!|q,\!|q%!tt0!|q=jp+01k!|q1O!|q4O!|q:l!|q3l!tT'k!|q9>!|q5?!|qEQBt!|i:!|`S!#9{0B1O2SC@!|`/!zC3!|`8iQB0!|`-AO2QB^!zC75G!zC,!|`+Z!#:R6!v'&B!|`Aj!|`N!~$&!#N}'Bi!{c<!|`%!'sk$CC!|c0z!s~0C2QBb!#Z'$!|c,eQBj!s~9!|c+@!|cDP!zm&OQ24fD!|c7!|^-p!$MK$!|c-!$`|-CAp!|[%Bp+01_QC@!|c,!|^Lp!|Q$CC!{6'[!|d%!tu0!|d=ip+01j!|d1N!|d4N!|d:k!$`f+CD!|g&k!tW'jf!#tf_QBs!|Y1!#MrR!#9[0A`O2SC!%<^-!z34!|P8hQA_!|P-FO2QA0!z075G!z0,!|P+e!#:26_!sq%G!|PA!'n}$CH!|SJ!}s&!#Mo'BZ!{S<!|S%!t-&!-Bq-Q!#v21BV!#a8'!|S,_Q!#sG:!#`8$~!|PDO!zY&NQ24fC!|P7!|K-p!$HZ$!|P-!|K%p!|H%Fp!|H%!}s$^QCE!|P,!|KLp!|=$CIQCH!zx%Z!|Q%!tv0!|Q=hp+01i!|Q1M!|Q4M!|Q:j!#:72j!|N'i!|NYQBu!|F$!|=1Bn!v|,!vw-p!$\u$!v|-!vw%p!vt$B[p!vt$B!s6$]QBW!v|,!vwLp!vh$BgQBaQBmp+01Y!v}%!#wJ/!v}=gp!}<$!v}0L!v}4L!v}:i!v}3i!v}'h!v}QfA!&8L&kQBvQ!$qySQBqp!vc%rp+01\QBp!$q|ZQBtQBsQBup!$r#9!#iq,O3SCJ!vn0!$r&'!vn-KfAO3SCK!vq0!s;&L!vk$YQ1ZfAO2SCMQ11Q!$q|,C!vm%!$q|CSCNO2SCOO2SCP!$wz%kQBvO2QCJeQ<]QCKQCPfD!s1$LQCOfB!s1$MQCNfS!tD'!$H1,!$]I+y!s/'|!+HO8!+HIN!$A6V~Q!/&]3!$]%e!$AW'!sr+9z!$@uJ!vG&!{n$!$jO%CQ!{n&G!$Zo%!'$$'f2f3!$?B3!%h-1jf2f1f6O4!$=F-!#4W%O3!$nJ$!sN$Q11Q!#>K,F!#>K@!%4T,!#5h'!s'$O2!s5'Q!/o9$fV!#5w'Ep!#Sy&i!s0$!t$$!s0+!#N3'6epB013?f2f0f1O7i3D1JpB213Dp!%5v,!#:;+!s$0!,21$m!sP$C!{H%!$[G$p+01HO8i3E2!/;X$3Ei3F3I!+Qy%F!s+$@!$?q+!s2%!s8,013@Q!$nM%8Q5hO3Q!$r-9QA@!sF$!tX$!$qJ4A!sc%!$q75B!s]/0QACQ!$pr-E!s^%!y8,!s=%F!s=%7{QAG!/u%'CR!s7$IO!t&+J!sM$SCS!sH%QCS!sH$L!sY'g03b;!$p@CW!s+$XSC!/tV$1QC!$&S$W!s+$XSCUQAP!t#$QO1g03b\!#4D%g!$&Cy!#RhJ!#pb$a!#fU$`!#\X-!#Re{SCV!#7h/jQAmp+01m!/GQ-!/GE3QB9!#;B+!#R,4O!$%c]SC!x,%8!wRi!uU3p!#U?%!uZ%!#UA/!#T2F!u-=!u''!#T'C!$&?0ASO!#gT-A4O4!#G&+B!&yt9bQAR!#}$-@:!#H0$]!t>1GQA6Q@N!#JS-!%,L1!#JS%RO!#qJC!/{Z$CX!#JPHA5Q@xO4!$'V+B^!%'E+!#JP7!t-&!->'-!#K&,!sj%XQA3Q@D!#JP-A7!%9e,!#JP6x!$'b1CZ!#JS5IQ2!'-@$Q!/L`0p+01dQARp!#J80p!$4dIQCYQCXQC!s9$!#BVAp!%y%@=!/H0/Q!$mK0!$k}&QAVO2SC[O1SC\!#<n&!$m$-YQ1WQC[O2SC]!$mfSArQC\QC]!$k0IC[QC[!$k0%C[!$k0$Q!$k%2!$jo0QAWO2SC^O!'<\0!s7$1!$jj,C^O2SC_QC^!$jj,C^!$jj-C_Q!'<\6!$48%!sq$!$l70hO2SC`!tH3`!tH3`O2SCaQC`!tH/`!tH0aQ!'=~:i!tJ&!,Hj;!,>c2!$|>'M!#Ec,!+x~%SCb!#E_%!#F-1!+xP'iO3SCc!$g>+!sF&z!+yi,!sf68LQ!+:c$!sB7aQCb!+hPB!+9Z/!$gm$f2Q8lO4f1Q@\!$goE!+8yP!%WLB|Q3IQ!+8=E;:Q;!+hlH!tnP8s!#H]G!$g~'zO3SCd!$g~`Cd!$g~0!tOG!$c}'Ce!$hS~!$hS/8|!$g_`95Q;C!#L13!$f-]!,SW/!s+$!,SO<!$e_$4!~U%f3Q;H!~r';Jf5!~^%!sI$7Q!#M+'IQ1KQBMO2SCf!#3H-f!#3H,f!$st$SC!&v}$3wQBNQ1Nf;Q;N!sJ+5f6!$f/E!$f%<!,Q2:!#;t&p!$=-%!$f1,!#uF%Q3[!'Cg2kO2O!#oW'!'Ch&mO1f2!'CL$p+01M!$ec&i3G2z!$eG$G!s+$4i3H2z!$e_$Hp!$eY'!$e;+!s-$e!#;G1!#9?4AyQA{Q!${d$A~QB3QB4QB5QB6QB7QB8QB<QB=QB@QBAQBDQ!$vdMn!$vm<iQ8LO3SC!,o:&!+w_+q!$v{+!#7%+{O!,0Z>!t-/Ac!sv:!t\+8T!sv5!,o5B3f5!#71&!s8%@\f5Q8mO4O!$x/[!,n/C8r!$vYDAQ!,o%'!,jW]!%7d_!+HB%PO2O!,l8$O!$y`~!$y`<!#:P$!/ykFK!$y$I!wDA!,R?$2O!$x^f!vp$92!+K%'!#80K!,lkV!$}%$!$yt'!,lk-!t39!%:q-!$z%[@!#<EH@@!$y~/!'UV-!$yE~!%0:$3w!,UR$!%01/Ci!$yc+!$yX-6!$yX7!#:T&5!#:w08!#FB$OQ1Wf5!#Fs'1e!,3v-f7O3QBO!,f]+!'W3&!sI'Q1e!,e`-SC!#_x$QC!#_v&!#:xC!#;+H!$z/2BPQBQQBTf8!$y&+Q!$y<%f5!$y42!,3Z'!u12p+01!&1t,SCk!u4&k!u4&!$y,$!,3;:!%=z,!,3/%!#;<5!#;:$f8fOp!'Us'p+01@f~OUQ1kQCW!#]?k8!$:sT!#=j$b!#]?$!$:q~!$:q&SClO3SCm!#Zk/kQB9p+01nO3f!&=W0f!&=T6QB>!#]K,!$:E3O2SCn!#[FZ!wSl9!$IDT!wS%!$IC~!$ICIp+01o!$IE0!$H9V!vr'O2f0!vpf:Q!$UO4QBB!~S$O3fH!yO1H!yO7C!$,b+Q!$Tuh!uKc;Q!$kHT7p!$kH~!$kHDQCk!%0O$3fI!w;1I!}d8R!w;,!$jnf!w9U!wB:=!wB,!%+12!wB0!}v-!}Y%g!wB%f!wB/!#b0P!wB,b!wB%W!wB&V!wB@20!w?$!}Y%23!}Y'U!$$x3U!$$x822!$of22!tV&21!#vz6SC!$ofo!~eQ!wse9p!ws~!wsF!%:i%!%S%,!w}%3f!%u+0!s5%SCp!|I3!sf%!&5+-C!,>q,!wca!wNZ>!wN,op!wS1!wN0!#4w,f:p!|J/!wN-!#kRP!wN,c!wN%X!wN&W!wNA1QCqp+024O3f!$230f!$206!w<&!%Aq,!|C3!tV'22!$6<X!w[;!#5#T!wk:A!wk+!v?$2!t{$0p!#Fn$!wk-!x'-!wd%k!|;%j!wk/!$7p2p!wz@!wk,f!wk%[!wk&Z!wkA4p+025!#50%7!#50&Y!#503Y!#5096!wk36!wk'5!#508r!#50~!#507!wj1@!wj,!we-p!%V1$!wj-!#5?,f!$K_$!%br$i!wj/!weLp+01[!wj,e!wj%Z!wj&Y!wjA3!|%&4!#5#06O3f!$IE0fN!|f=!+sO,SCs!w|35!w|'4!|ik!|H~!|H&!${C$!#9d$jf5!|H~!|H9QCs!|C%3f!$WR0!s5%SCt!wP96!#586!{~W!#4fkE!wD,6!x|$p!~x'3!wD/!wa/!#4f$o!#4f$n!{z/!#Rb2p!wX@!wD,j!wD%_!wD&^!wDA!s'$9!#4f%;!#4f&]!#4f3]!#4f9:!{h3:!{h'9!#9Sp!#4cP!w^1C!w^,!wT%!wK,!w^0!#4r,f!%+a$f!$ms$f7!w^,!wTGp!|-+!w^,h!w^%]!w^&\!w^A6!{K&7!#4Z09!/KZ-!/KN3!sZ&8!#4Q-u!wg38!wg'7!wgc!wBHD!wB,5!wG2!wB0!#4X,f@p!wI$!${-$f8!wB,!{uLp+01_f4!wB'i!wB%^!wB&]!wBA7QCup+02:!/5o-!/5c3!w3&9!#BF<9!w0'8!w0a!#4NkI!wR,:!to$p!~`'7!wR0!#4k,f!s2$3f!s4$2!#4N-!%V02p!#4b?!{n,n!wR%c!wR&b!wRA<p+02=!#4N%?!#4N&a!#4N3a!#4N9>!w[3>!w['=!#B68v!#4Q~!wX4F!wX,7!w@2!wX0!#4`,f!#[y$f>p!|:$:!wX,!wIBp!|61f!#E8&1k!wX%`!wX&_!wXA9!{_&:!#4H0<!,g]-!,gQ3!sZ&!0E%,SCw!wa3;!wa':!|>[!w1?G!w1,8!w62!w10!#4O,fC!w8%?!w8%!$r,,k!w6Pf7f3!w1%l!w1%a!w1&`!w1A:QC!{^$=O3f!#Xs0!s5%SCx!w-9<!#4C<<!w'';!w'Y!#4;kM!wV,>!u[$p!~M';!wV0!#4X,!#4;$7!#4;$6!#4;,!#KI3p!#4O?!#4;'22!wV%g!wV&f!wVA@p+02A!#4;%C!#4;&e!#4;3e!#4;9B!wS3B!tV'Af!#Ac~!#Ac/!#8adEp+023fA!v_$f=!#8a[9f5!#8aW!{K&=!#4/0?!,<6-!,<&3!sZ&!,nK,SCy!#JU,!#8E?!vV6J!vV,;!v[2!vV0!#3l,fF!v]%B!v]%>!vV,n!v[Pf:f6f!vG$o!vV%d!vV&c!vVA=QCyp+02@O3fX!#3T0X!#RN<?!#3Q<?!z|'>!z|Q!#3IkQ!wK,!vs$!zP$@!u+&!wK-!#3f,!#3I$;!#3I$:!#3I-!#Et2p!#3]?!#3I+6!wK%k!wK&j!wKADp+02E!#3I%G!#3I&i!#3I3i!#3I9F!wK3F!tV'E!#3I~!#3I&!wC-L!wC,!#7a,p!#>X$!wC-!#3X,fH!vO$f!u{$5f!$}`+!#7aLp+01gf<f8f!wq$1!wC%f!wC&e!wCA?!{:&@!#3@0BO3fZ!{w1!s5$SCz!{z9!%2t,SC{!wX3A!wX'@!wXKQ!#;[_Ip!vz$Ep!vz$A!#;[[=f9!#I]%!#;[51!#;[<QC{p+02CO3f[f1!vd/!s5+!$p%$1O2!vh3B!#3d<B!#Aj%!#;bJ!#3\kU!wJ,Fp+02!vw$!zq$C!wJ0!#3y,!#3\$?!v]%>!#3\-!{d-p!#[]5p!#[T1!#3\':!wJ%o!wJ&!+^X@2!|f$I!#3\%K!#3\&m!#3\3!+^^92J!wC3J!tV'I!#3\~!#3\&!w=$O!w=,!#7i$p!{k+!w=0!#3n,fKp+029fGp!{o$C!w=,!#7iF!{k,f?f;f!wf$4!w=%i!w=&hQ!'O11!$q{$k!ty,A!t~2!ty0!}t-fL!u$%!wp$9fD!ty,4!t~Pf@f<f!xb$5!ty%j!ty&iQ!'B?0!tt$!#9o-!}$&!/Na,SC|p+02GO3f_f5O3SC}!}r,!s8$!}r,5!}r5F!}r=Ff7!#:3MSC~!}un!$8U+2Jp+02Ip!|/'G!wc0!~:-!}u%C!}u%B!}u/!#:x2p!~1@!}u,>!wc$23!wc%22!}u2SD0!}x2!y5$M!}x&O!}x&21!}x3!s8-!}x1N!wI3N!tY'M!}xISD1!}{]!su'!$mQ$!uM-C!yB&D!#<`0FO3f^f4!#8z-!s5+49!z#,C|!uM3E!'1K%2D!#8dJNQC}QC~!yvk!ytVU!v$$fQp!yt$M!yt\IfE!#N3$!yt7!$l],Q!yt$!x>_f0!x1,F!x1&G!x11IO3faf7!x1/bf8!#39-8!#394I!#39<If:!xG%H!xGG!tC,cf9!tC/9!tC5J!tC=Jf;!#;,K!yWuNp+02Mp!~\'K!yW0!yt-fY!wF$!y^%FfQ!yW,!#9t2p!yk@fMfI!#DU$B!yW%7!yW&6Q!%wr1D2!ttV!zi$G!#6C$F!#6C-!ttR!#6C'!tt7!#A:<Pp+02Q!#6@%SO1O3SD3p+025!#6C35!#6C9!$=@+SD4!y9&R!t\'Qf!#A@~!#A@$!{9%ef;!{9/<!{95M!{9=Mf>!t~%L!{9G!t2'=!t25N!t2=Nf?!#9RI!|CuR!wR$!x_+O!zM0!zj-f]p+02K!|J%JfU!zM,!#IF,p!#V85p!#V/1QfM!#My$F!zM%;!zM&:Q!%[70SD5!ttV!|C$K!|C%J!|C/!ttR!|C+!tt7!|C=Tp+02U!|C&W!#?]&9!|@49!|@:V!y13V!tV'U!|=ISD6!|@`!z}%?!z}5!/cR-D7!tu3QfB!tu%P!{$D!&-Nm!y2%U!w?+Sp+02R!y20!yJ-f`p!|z$\p!|x$X!y2,!#?V$p!#QW5p!yA6fTfP!#KE$I!y2%>!y2&=Q!&%39!tqM!z}$N!z}%M!z}/!tqR!z}+!tq7!z}=Wp+02X!z}&Z!z}'<!z}4<!z}:Y!y-3Y!tV'X!#8<~27fY!&%-e!wr%!wm-p!{^%!wr-!wm%p!wk$_p!wk$[p+02Lf!%Pu+!wmMp+02>fSfO!#T#$H!wr%=!wr&<Q!%}f9!tqT!ye$L!ye/!tqR!ye+!tq7!ye=!xq$W!ye&Y!ye';!ye4;!ye:X!ye3X!tV'W!yeyfU!%}c\!wa%!w\-p+02P!wa0!w\%p!wZ$^p!wZ$!uv$KfV!wa,!w\Lp+02=fRfNfJp+02G!wa%<!wa&;Q!%z@9!tq[4!tq\!yT+!tq7!yT=Up+02V!yT&X!yT':!yT4:!yT:W!#ET,8!yW&W!tY'V!yWqfQ!%z<P!#@jW!#B`j!#@jM!#?4DfM!%sCJ!ud%!u_-p!#G<$!ud-!#M,,!#==$JfXp+02IfT!ud,!u_Lp+02;fPfL!#a\$E!ud%:!ud&9Q!%or9!tq~!tq<!wW&!tq7!|/=!~#$T!|/&V!|/'8!|/48!|/:U!#6]2U!tV'T!|+afI!%olA!w-%!w%-p!#NC$!w--!w%%p!w#$[p!w#$Wp+02HfS!w-,!w%Lp+02:fOfK!#iR$D!w-%9!w-&8Q!%lC9!tq~!tq>!wI$!tq7!xy=Rp+02S!xy&U!xy'7!xy47!xy:T!xy3T!xy'S!xyYfE!%l?5!vu+!vp-p!&aB$!vu-!vp%p!vn$!u'$Hf!ta$GfR!vu,!vpLp+029fNfJ!$+]$COOSD!$,-%!vx%7Q!&d]0Q1mQ!sH6!wB=Qp+02R!wB&T!wB'6!wB46!wB:S!wB3S!wB'R!wBQ!%l]-D2QD2!tw+!#ZW&AO3SD:!td0!s;&;Q1NQ!%jF$!#ZI,!%jF$!#ZIDSD<O2SD=O2SD>!%jF'D2!+x-$D:QD>g03dH!'|k4!#\U%O2SD!+w=+D!+w='!#\y%QD7!v7$!vy%5fkfAfnf9O7QD:e!t1$;QD=g03fE!uM+kfAflf5!,}U$CMQD<f!tH$D4g03h!{D'O2g03hRSD@!vW$1!s='3SDAQ7{QDAO1O2Q!sE+!y#$TO3SDB!sE$BO1!|@+Ef!tm$Sf3!vL%!s,$<f3O1O6!-O<+p!}X$3SDC!%hO'!&kM$!#@3,H!#@3@!%hO4!#H9$VO!%hO%2V!%,I%Q@U!#HZ&!#Tv%!+Wl-DDp+02YO3SDEfqfG!wY&!tS%O2SDF!+$k4!#Bu$!+j@$!,9}8!sC3!+w`/!sC,!1ir&O3O3SD!&Kr$f?f;g03i!w+$VQ!tn&QDFQ@b!yO&!+Y#`@3!+#<'!s7&2Q;E!+X7WOQ1eQ@7!'Jk'@!-V%$O2!{y$!%nF-2!+WN%2!+WN,!sf&!uP$!sf%!wB&QDD!'}F'eO6Q@cQDEQDF!'|E%DGO1O!'|E-2V!#:q$W!wb/!wO,!w<-!%mq'4f0f3O7i3I1!s9%If0O1!{5$CO1f5f4!w2F!%<]l!%P7%E!%<]K!%<RV!,kC%!+->'BJO7SDH!%=N_!%<y$!sz3I!%uEQAI!/zN,N!%uQ$2O2SDJQ3YO2SDK!s=%Q@^!+,T$O!'Q$$!z$%!#7%$!#7/&!z4+!#UI$Wf1f4!%uT&O2i3J2NE!x`$Jf0O1i3K1sn200113K00021113I1113ApB213Kp!%sxCi3L5RECS3!sQ$Li3M3MI2!s3$M!%p^$!%p\'10121!%p\,si3N3WM!sS%N!sSEO3MU!sS%O!sSCfP!-|n$!s2$!sR&11!sR9!s+$1!sx+!sL-12X!sL12!sLH3!sLH4!sLH5!sLH6!sLH7!sLH!%p,$!%t\nClO3Q!%;H\!s-&8!/o[$!tdd!%>%2p+!&Qz$p+!&jL$3p!&Qj'!&PmN!u+7!}L+8eO!'=B$!%|OAn0112o01!'~j$f0!+KW$!sJ&oODi3P!|{$!%D&$PQ@E!/,=,@>!/,J62?p!%6_&X!+nN%O!/,s,ODi3Q4Heqm!sy$Qi3R2m!tD%Ri3S3WM'!s3$Si3T3WM!u0%Ti3U3MU!s@%Ui3V3dWD!s3$Vi3W3MU!sM%W!s9'X3dSC!s3$Xi3Y9diet_hull!s9$Yi3Z3dHd!s3$Zi3[3dH!s@%[i3\3dH!/K2$\!sf%!sY%!sR%!sK%!sD%i3]2C!%Fm$]i3^3MI!tl%^i3_2HB!s2$_ODi3`3sf!#53$`!s+$Qi3a2m!&%H$!t8%S!s+$T!s+$U!s+$V!s+$W!s2-!tV<!sDF]!s+$^!s+$_O!vV%`i3b3sfE!s3$b!s+$!tO%W!x8&7`!w|1!sO%!s-,OD!s2'!y`$S!s+$U!s+$^i3c!yL$'!s5$ci3d4RECi!s4$di3e2QM!s2$ei3f1Q!s1$fi3g2m!&+u$gi3h3t5x!s3$hi3i1q!s1$iQ1!20[&3yQ3|Q47Q48Q49Q4;Q4<!/MW%!&%0v!1pn$f!&$|+fdfcfbf6faf5f!&$m'!1pn5!&$O%f\OOfQQ22f!&T,=fjfkQ2wfmO1!${O-!${C3f!&Sl/fl!t/$k!#Y6`!#5jJSD!$O[%!-o]&!v1,\f[!1pL'!~f$fbfc!%}r'SDM!1pP'!+gW$c!s=%NfX!s['Ifc!'LU$DOO2SDP!vt&!1pe3!1L{'2<f!2eP$4?f8fTOOfIQ4{fHQ24f7!w&-!'5LP13g!s+$h!s+$iQ!#z5,f[!$&15SDQf=f1!#F@[DI!#DB'DH!&9nTQ3]f1O2Q3dO2QDK!#Bz72f]!0m^$!#Bu$pB!+F60DQQ1Vf[f@f1f!+Fi/!yW/!-vo%!+\\v!yc:f6fYf5f!+\A'!xx7!|n&!xj%22f!+[r=fbfcQ2wfe!|n$!+[f0f!+[c6f!+[`/fd!t8$!+[Z~!+[Z,Q1n!#3O&!v4,TfSfR!|q0Zf[!|q-R!-nN'!|q%!1Np$DS!2S3+If[!#X7$2SD!#gd%!3$75B!w$'OOfAQ2Gf@Q!-r@K!,|L7!+Je0!,<S'DU!+JE<!sI'V!+JK%DVO2O3SDWQ@lQ!+JA7!st$!+JA,p!sA&!,<5$Q4CQ@oQ4f!+J+%4f!sv%XO4SDY!1ZmH!-yg&DT!&4W,!&1%0fF!sA&SDZO4Q5r!sh1!sL'!+}c'D[!sz'R!&3}3fB!&2b-7S!sq1GQ5A!sW3D!s}+\O!,Gh;f!,KH'D!,9V&DSO!1,j$O!&4z>5!'#52f!&[/&SD^O4Q5<!t>9!,<>'D_Q5LQ5?!t4$6!v92CQ5U!s`3!&bZ&SD!+9:/!sL2!,F<'DaQ5_Q5I!#P:&f!+O>%!+88%!{X$O3SDb!{u'!-%S,!s/&~O1SDcO1SDd!zB,eO2SDf!s[4!s^$2DO1SDg!sS,hO2SDi!+P=1Dj!|R2!+P:1DWO2SD!2S'%!+P:'2GO2QDk!+P:2DW!+P:@!{5$O4O2SD!2M@%!+P:$!s^$DlO3dQ!+P5P!-$c1If\!#3K'm!{p-Da!xE0C!s\1eQ2?f[f\!&=E-D`!xy$5!-961GQ5YQD!'U=/D!'U+5f\!sm&!yh%!zx?<Q!}E1D[!z+$`!|h8\Q5AQ!|P%!z0'D]!zx$R!yp+Bf0fAQ24f@!#9b,!#7b$!+N0&Db!+Mo%2G!+N0+DXO!+N0+2G!+N06DjQ@|QDbQ2FQDeQDh!+N'%DX!&9;%De!#ig%1QDh!+N'+DbQ3TQ!+My1Dm!{Z$f0!+My<f!'k2$O2!sP,!#Gq$!+Mfv!#G`%!&Z_+!#>:%6f]f5f!+MK'!#Gi/!#>1&!#>%$XOOfMQ22f!+L|=fffgQ2wfiO1!%Vj-!%V^3fh!#=x/h!t/$!+LX~!+LXP`!}-3_!}-+n!}-/[O4!1s@,R!}-6^f_!}-0!,$K%H!}-36rQD!+Y`/5\!}-6_!}-'V!}-B7SQD_!~?0IQ5<!/&n'!,XX1?Q5r!#3K$!#88+CQ5YQ5M!}-+!+Ir+DfQ!#6e2fD!#|E1O4i3j3K31pB113j!+Ip9f]!{g/SDo!+I`/wO!%xj'w!+I%&xO2SDpO3SDqdSDrQD!'oc$1QD!#st$!+H\0!t6+`!#LM%s!x2%tf0O2SDu!+IH1w!+IH6!x_$1wO2SDv!+IH-Dt!t?/f0!sJ&w!+IH3Ds!+IH$DxQ7BQDsO1SDy!t6/Dx!sb&z!t-%AMQ!+G2+fb!#n4$7=O2SD{Q1wf1O3SD!0GR&!s9$O3SD}Q7sQDO!++Z%OQ1WQDO!+0[15!195$SD~O!+FC34!19Q%!+08'5t!%}v'Q7~!sb'O2QD~!+F%0!s@&!+F%26!t;&E0!&7k$E0!&#2/Q83!sI'!+0727U!s`&1!uA%E1Q!+EG2!sI&!+/l/:!t/%Q!+E&0!s<'!+/I0fi!y$%E!+Ho%E!uH,!+/3$!s?&SE3eQE!&\;'1Q!+Cg~!+Cg3KQ3IQ!+CN,SE4!&0&`!#q5$?!|m'!&BN&E5!s}+!+Aogf!+TV$Q!+A]6wO3Q!+A0H;!0V%%77!s1'fkf6f8f!+@b1f!+@_Ok7!0e6$!#e0$k!si&!+@]$!/up%:8g03k2SE6!/yC/!#L0$!s/$O2O3SE7O2SE8O!2bR4!1E,$E9!~g&oSE:!t%&41!sS+Q:8f0Q!sf$!sP,!/wB21W!sH$O2QE:Q2_Q1=QE9O2SE;!sJ,!#4V$41O2SE<!sU&SE=Q6G!se+!1^D&E!se$!1_E':8Q41!tQ,eQE6g03kWSE>O6!,Zk%E6!,Zk+E7O3O3SE?Q6F!s?$B!s9%!t,+?QE9!1yC1!1u:2!21%<5zQ7T!#9d$SE@!#:y3!2:b39~!#:k$!21H<6s!ss%AO4SE!1qh$Df!1q9$I!#SZA!,i&7>Q!1fm$!#K8%ECO!#S<2ED!#S<%ED!y:%E!,hf/!-O}'1JQ!sd$!#S<,W!sA,1a!sA&E7O4SEF!#S'/!v9G!s2&!&\|&E9!#Ng&EG!vR'EAO4!1tr:>QDcO1SE!,i%'O2SEI!vW2!#M_1EEO2SEJ!#M_1DfO2QEJ!#M_2EE!#M_@!ui$O4O2SEK!#M_-!s^$EK!,h<V!01s16!2C|1!1t8%6uO4SEL!1_u;!si0!2C$$EM!zH&O4SEN!wb3!1r~4!01v$!{l,!1rK4!{l%SEO!wh$LQEI!1`G$J!#L`3t!}%%!1qc13m@SEPQ1z!#32%QQ!#4O,EQO!/~]-=QEQO2Q4l!{k$<g03noSERQ1Bg03oYSESQ:EQ1zO1SETQ:EQE9O1O4O3SEUg040ESEV!t8'!~f,UQ!tC$!1k3-!1g&'!vBG!ze'wQEOO4SEW!u~9!}r7!,%f4!,%{4!#^x15!2X>$EX!}y%Y!~&'Z!~=5[!s95\!~P'\!~P%]g0424QES!~7&!/QF-!sf$!~R-s!sA-Z!sA0!#30/!,lW$3SE^O4SE_!#^r5!zq>E!,-}'!~m+Q!~m+`O!#Jf'!w'&!~m3>Q!~e1a!zJ4!~e1]O2SEbO2SEc!~h0EIO2QEb!~h4]!~h'SE!~k;_!~k+e!~k0]O1QEe!sa$f!~nT!/[m17U!~n1!1gB%7WO4SEg!0;W+!1fP=7!'si$Eh!0=9;!1f04!{O%SEi!x,,!1eX4!#3e+jO4fMQEa!#T1$K!~n7UQEQ!~n0Q:8Q!#@X12@!#@X%2@!yn%kO2SEl!#@X62@O2SEm!#@X+n!#@X;lO2Q!sP,!#@X6l!#@X$n!#4$&mO2!sG,E<!sG&SEo!#@J&l!#3[-o!t+$!#@J1!tC'eQE6Q!#@E:k!#@E$p!#@E,kO3O6SEq!t''pQEm!#4`$SEr!#4c%!+$?v!/h`%!&;i+!#{%%6fef5f!&;Z'!0IG5!&;<%f`OOfUQ22f!&;3=fnfoQ2wfqO1O3f!+#K0f!+#H6fp!#Z-/p!t8$o!#zy~!#zy,Es!|40!|}>EhQ!#4a&SEtQ24Q!{y;!#C]E!#8f-a!#7t&u!s,%v!#864w!#86&w!|B%x!#C`/!2jK-!sd$!#C`9^O1SE!010$EzQEkO4SE{!#Cf0t!#3=+!~vA!s2&!#7}'!#g9&SE|!vB%O4SE}fM!#Ci65Q20O1SE!1{:'SF0O2SF1!#3a3!#8,0xO2SF2O2SF3!#8,0aO2QF2!#8,3x!#8,'F4!#8,9{!#8,&F5!#8,/xO1QF5!sa$6!#8,S!/a<1:0!#8,0!0O>%:1O4SF7!/l8+!0NO=:4O!un$8!zA,F9!#802!0N24!#80%F:!{;,!0MZ4!2^Z,NQF1!0M'$L!#8,6pQEm!#8,'!#4T%EsQ!xU$!x'4!#x~B!#A>31!#A_4!#Az75!3kp$F;!|10F<!s3/=O1!s$ASF>!|a&F>!{w$F?Q@lg042`SF@!#At5!sy$!|f,!}%/!tI$!#yc+1!2B03!{Z&MO1SFA!tV3B!#z9%FB!tV%CO4SFD!}L&!vy$!,E<%43RSFEQ1<QEQQEmO3SFFQ4{!#Ak6!|g-GO2SFH!#tG1FI!|xAF?O2SF!#Mf2F1O2QF!#Mf3F?!#Mf@!uC$!|r%!#Mf/!s^$FK!#tG;!{G/!{$A!#3y,FLfNf0!{&;!#q[&FF!#qB%F1!#q[+FC!#q[,F1!#q[6FIQ@|QFFQF0Q4zQFG!#q[%F!-q,$1Q4zO2SFM!s4&FG!#q^+!vP,hQFFO3SFNdQFNQ4O!s;&3T!#q7%m!#>8v!0`]%!#>8+!2R3$6fgf5f!&I['!0$#3Yf!&I=%fbOOfWQ22f!&I4=fpfqQ2wfsO1!%t$-!%st3fr!#>//r!t/$q!#>/~!#>/,FO!#7gD!/~c1E2!#7g0Z!0]<-!#IB':;O2!#yS%SFPQ!0#i2G!0^Z'FQ!#86,!#Up0!#px$i!u_%SFRQ!#M;-!t|6P!/}9&!0a_0@!#Q{&!0a419~!0a4&!|Q-=Q5T!|Q+SFSO4SFTfO!#q%%0Q4{Q!#3G2fNQ24fM!#q%-!v|$o!#8e%lQ9}QFLfNQFH!}B2!#8e3!#8515!#6;3!s%;!#6\,!3}G$!s$CSF!$3@3SF!$30&F!$30$FWg044?SFX!#Aw5F!$32-4Q1>Q!3Px$SFY!#8D0!tc%!3|R/SFZQ4DQFYQFZ!t8%[O2SF\!#87%!vK$!#7p4!ua,}O1SF]O1SF^O1SF_!s~,`O2SFa!#5I3!#7w0WO2SFb!#7w2HO2QF!#Ru3F!$,@A!u'$!#7w$c!#7w/WO1QFc!#7w5FTfOf!yL6!#7<&!#6r%HQ4lQFY!s2$[O3O3QFag044kSFdQFGQF`!v^$!';]&!up%eO5!#6`$EqQ!#MT'mQFO!tD$QFa!tE2!#HkB!s/$!#HY%F!2[J4F!2[J&Fg!x5%h!#HY0!#>q-!2[E&!#H;&Fi!#Y45!#31-!~x2FR!}N+Q24Q!}Q%j!3hx'!z1/!$4#,FkO2SFl!w44!y#1hO2SFm!y#3aO2QFmO3dSFn!y&1!2ZO'SFo!y,:i!y,+p!y,0hO1QFp!sa$q!#GrS!0'&2Ifj!#}N%!#78-=!#5B-!#HM2!'>v$!$#5$SFrQ!04g2G!04V'Fs!wF,6!#7@6j!#7@&t!0oqD!0&9&!#8x/X!#7@&!#8m1;\!#8m&!#7@,!#7p$!#7@'uO4fPQFlfOQ24fN!#HpH!{p%jfOQ!y%4!#71r!sM'F;O1SF!#Q|3!s$7SFw!s95x!|p'x!|p%yQ!#748w!#74+!#7#2!#7,-Q!t05z!#71&z!t0%{O2SF|!#71&jfOQ4{!|NByO2SF}!|N3lO2QF}!{Q$~!|N1y!|N+G0!|N:|!|N'G1!|N0yO1QG1!sa$2!$<r>!{A/!{02Ft!#3P0!ya$f0!y`;!#78'l!#78,{O3O3SG3Q4{QFdQFkQ4z!vc${QFMO5SG4!#7-$!$/:$1!0pP&!|P,<f0O1!#yh-UQE;fif5O6!sO3i!sO$1=e!sS$!-=B0<!0jZ$!s8$jQ1ZfoQ;X!#3OE!0DE0;Z!#3H0!05m%;_!05=-!0By=;b!sf$!vt/!t<0!0B@3!#q1%!093+!0AJ3!#L5+fQQ4{!$[<$O!#BC4f@Q2@QEmfNQ!1[&C!$t1V@Q!11}-!sSA4^Q!12R1!$'D9!$0m+2!1kc$!/0Z&O!1[{+G5!yS4!2MN4!$Qn&G6Q2;!4=H$!yc&!sb&p!sb,G6f0!$5#&SG7QA9Q2;Q1SO1g046WO6fjf6O6fDf?fJfBfAO:!#u$$!$cH'!$cB+!109'!1+0$!#F\8O7O4eQFF!si9!s-1!s+$!'h`$j!$+U+!s2%!s8,013j!#3M%Do!'g+$!$91:Du!'h`1!$8b-Dv!'h`-!$8O-Dw!'h`0DxQ!$82,Dz!s^%CTQCUQD|Q7{QD}O1!#9U%gQDL!}/B!#nh'DP!}#/RO4!1+E,!+5:&DMO2QD[O4O4SG8Q5!2WD4[!3@B$G9!#Aa,!$A%&DNO2SG:!~+$!#=2?!3>C%!1+q,MQ5a!$':%Q!3Mh2BQ5WQ5C!#=2/?Q7SQ5=!#=2%G;O4fIQDi!$\9$G!#ECO!#<65!#<K-:O1SG!#]t%SG!#]p3SG>!s95?!#<1%G?O2O3SG@!#E{;!sd$!#gV,!$Xi,G!#^1,4B!$Xi%!s/$!s{%AO4SGB!#FQ5!x#/!wn2G:!s2'!'bL01eQD!-$F$SGCO2SG!$W;&!x7,!w&&!#M;4!$SN+O2SGE!wI2!#=O1G@O2SGF!#=O1DiO2QGF!#Lx2G@!#Lx@!ut$!#=I$G!#=I-!s^$GG!$+YE!3@z=N!#E9<S!|H1W!$'<%!|=-]!zi-`Q5a!{y&SGHO4SGIO4fJQGE!37c$H!#Dx5!#tw$D!-j',GA!#>>$JQGD!-i^%G!38n'!$7o&!~A$!$G=%GDQ6F!si$B!sc$Q6G!xR'!34E&!-HS0fcQGC!-HGbE!'K`+@KQ@I!-GxRf0Q1eQ@L!{L&!$=v$f0fd!-G]8fc!u`$!#@20fdO2SGKQ!#@0'iQ6c!xi4!$9C?!xi/!$8L%GE!$4s3!#Ym1!3Js$!yuL!s2&!}?'GK!}%0SGL!}+$!yB:Q4!$9qN3g!#4L-M!#4_4N!#4_&N!#3b$O!$9q;!sd$!#4_+!3K9'68!s<$>=O4SGP!#4D/!u@%!|PA!v',N!u{+Q5XQGH!v'%Q!3dj;>Q2CO1SGRO1SG!#[:'SGTO2SGU!|q4!#4<0OO2SGV!#4<1GEO2QGV!#4<3O!#4<AP!#4<'W!#4</OO1QGW!#4<E!zQ@!yE2!{P%eO2SG!'u+0SGYQ!$={C!$9?&!$=b,GU!{F5!#4=04sQ>FO3SGZQ4s!#42&!$y4,4rQ1WO2SG[O2SG\!sK96!2Wv&QG\Q!3K$'!/\X&!si&!-w/1G[Q4rg048IQ4rO1!-vb'!}-/!y8$!x^4Q4!$o\R!#>K-!s21;7!yo%]!|G/^!|Z3!s$3SG_!|j'_!|j%`Q@lQ!#u;7!st$!#>K,JQ3eO1!sF-]!#u@0KQ!#tj$!-eV$SGaO4SGb!}2&!v/$!#p~%EQ1<QGKQ1tO3SGc!|X9F^O1SG!#]_+G!ys$!$j`4>Q!|u/gO2SGh!#u71Gi!}-B`O2SGj!}-3UO2QGj!}-4`!}-Bb!}-+k!}-0`O1QGk!#u7;!|6G!}',z!#4E,!|D,f0!|C;!#uB&Gc!#T{%GU!#uB+Ga!#uB,GU!#uB6GiQ@|QGcQGTQGeQGg!#uB%G!/KI&G!$gw+Gg!#u?+GcQ!$gw-!xi&X!xi$!$gw0!sA%!#3N$gO2!sH,!#N$0!v?/!$%e=F8!#4P8hO2SGl!#D|3!s|/!1P{=F8!w=,!#yx=;\!t&'fNQ!$bJ&GfQ!zW3!#P=5i3l3K17pB113l!$bJ'!v:/f!v:&SGm!$bB/!/4:%!s1$!$ak&tO2SGnO3SGodSGpQG!35k&Gn!#OX+!46L1i!#SV$qf0O2SGr!$b71s!#PS,!s_+!vo$1sO2SGs!$b7-Gq!t4/f0!sJ&t!$b7/fiQ4UfiQ4Vfi!1>O/k!,oj,fiO2SGuO1SGvO!1>O0k!,od5Gu!#40$w!1>OEkO!1>O&kO!s<$!1>O?k!tA'!w<%!s\&2O<QGvQ2aQGuO!,odJGuQGu!|A'u!0AJ%LO4QGwQ3`!1@w$!,o[%!0cx$!1>O/kO2SGxO!+&A0G!,oO2GxO2SGyQG!,oO-G!,oO/Gy!+&A+:}!ul'!#H?=!'g4C!41^DSGz!t7$!#[K$!x'%!z-%{!%4}$G|Q!4110SG}f0fnfPO2SG~!#HJ$i3m3z1!1m;$mi3n3H!s3&!'a,$!41',SH!zt/fi!zG%H1!-3>74G!+Gm%H!4by$Q2if2f1O!'fx&H!s8$!sI$!sX,!-32$H4!-32$H5!$ab%H5Q2if3f!$fp'g048!-3+EpB013ASH6!tk&H!#KA$!-3#&H7f0fkQ1sf1O3SH8Q2i!s5$!2:q%=Q!$S:$!#bz%|O2SH9O2SH:Q1!$SE,!sJ-!#o6$mO2SH;O2SH<O2SH=!$Se1H:!$Se,QERQ1BQESQ!$SS$H!$SS&H>Q!$SN$H!$SN-H>Q!tL$!$SN+q!$-Wv!0=#$!'>d+!$-h%6fkf5f!'Gw'!43c%!1/`0!$-W$fOOf[Q22f!'>-=ftfuQ2wfwO1O3f!'GD0f!'GA6fv!$-`/v!t8$u!$-`~!$-`,H?!#?;0!s+;:Q5T!$BR$H@!#Z'0If!-'&%HAO2SHB!#`F,7T!#j?/!10:3<F!$y#+5ZO4O4SHCQ=k!tI1G!0z%&SHD!#=\+!$0E'!zL%E!tw-!#=g,!zr$F!#K90HG!#`y;;[Q6!t7$H!0}O/!38T+:QHE!#={+!0};1;y!0};+!#>1&9~!0{{0@!vc&I!tY%JO4SHKO4SHLfSQGf!3`D$Q!#J0'E]Q!$XU7!vE/!v42!v%5H=!#@`3HKO4fS!#GT6!#Gy'O2SHM!t^2O7Q!$X<1Gf!$X<&SHNQEdQ!$WHUH!%1t3n!yh&O!#q-/9~!w:/!1&r4<K!ye-=!w#%PQ=!$N305G!xT,!$%x,;!+kh5fnO2SHRO2SHSO2SHT!#}^D;d!{[$SHU!{^0!1m}+:QHT!yW,!{Q2H@!1&T'!yW+;\!z=05!-Pa%HV!uV%WO4O4fTQHM!3Lw$R!#Ro6!#7;:<!#7;$QH=!#~F&<:!tV$!u}'7~Q1yQH;!#;l$Xg049JSHY!s;%!#sW}!$w`%yO2SHZ!$wc&H[!saAHZQ3AQ!4JJ$4aQ14Q1RO1O3SH\!#sxM!tC%]Q2iQ1y!3>6&!xm$^!#t-/H!#Ch$!+BS1!2<,-KO2SH`!2<$%r!+C,:!sX$H`!-tI%r!+C83SHa!+3#-!#BHN!wF[AQ@!1OK'Hb!$}QAAQ3AQ!w$-!#CcBQ11QG|!#Ek+!|x%1O2SHcO2SHdQ2iQHcQ!w5%!#Ck-Q!#C`&!|I$!#>w%XQH=!#~31!zs&!1/i$1!#e,&s!#?7v!0U<%!#?7+!1G~$6fmf5fl!#?7'!3X&$!#?;0!#?7$hOOf]Q22f!'MA=fvfwQ2wfyO1O3f[!#?70[!#?76x!#?7/x!t8$w!#?7~!#?7-e!#8?E!,,|1Ifo!#8?%f!#8?/;\!#5z-!#?_2eQ<N!#8?,!#nr$HgQ=!/gr1G!#7<+h!#8?,Y!#8?5oO2SH!#RA$Hj!#8<'SHk!#8?<`Q9~O4SHl!#:8/!$G2+:QHj!#8?,!#:'0HI!#:'&!#8?,e!#8}/5F!#8?%m!tY%nO4O4fUQHM!$dF$S!#lP5<:Q3Tg04;BSHo!#<;'pQ3UQ!#L<1Ho!#Kq%!#LY$O!#Kp&!3H6%QCQ!sO,!sA$!#TK%!#LY$rQHq!sF,3!50}'!#L;';_!#L;%0!#L;B!tg&Hr!#L8-f0!y/$Q!#Q%W!#rYC!30c&!#OT$s!#5H't!%3{H!%|+$!+:p'SHu!#5QF2i!#X7%Q!4uk$p!#5:0f0fpf!|s$212aO!%^N$s!#5E$!1{6$Hp!#5E$!1{D-11!s/$1f0!{-&!x^$v!s;%QA=fpQ1SO2Q4f!s9%g04<?Q1Ifp!y1&wO1Q1eQ76Q1ug04<\SHxQHw!#Y0+SHyO2SHzQHxQH!1F//QHz!1tH0!#][/1!s41QHv!#PD/1QHiO2QHo!~_&!%qe-!#WN$<fnO1QHRO3SH{eQH{fE!wz$!%k'&!ut&{Q!11D%3Q!4sm&<l!&0X1fr!10i&Q!4rt$!#6/'Q1efv!uK,!#NM15!#NM'!%bR7!4rd6<qQ!1-m$1p!4rS+[f5O3!#7]%\f6!#cB'}!#:8v~f}f|f{!#:8+!0hk$6fwf5fv!#:8'q!1[P&!$qe&f!'JW%frOOfgQ22f!'JN@!0dL%!%x|%DO1O3f!'JK0f!'JH91Cf!&=:01!,9q'B!%LN~!%LN01n!0ku&!vI,rfqfp!#9\+=5!$92&o!#8{/!{x$|O2fn!#:f+!/#`$SH}O!56{&!4cA%!#>>-!sl'<!1/u$!%m2$jOOf_Q4{f^Q!%m2o!3aG%<fpO!%?g&!|K8u!|K02?fufvO2SH~!|T3tfv!|T=x!|T:x!|T$w!|TB=7f]!|3-^!|3,p!,B1$!+x@w!{$$@f~f}!xq,|f{fzf6fyf5fx!|<+!0r1&!|@/!|<%tOOfiQ22fh!|<A!0QD$!|<&F!|<$g!|<1g!|<:E!|<3E!|<'D!#C`~!#C`,I0!|?&!0u:%!vL,tfsfr!|?-!$BK&SI1fq!|B0{O2SI!s@$3!|q,If{!|E%I4O2SI!'wD%!#4>'!|L-Q4S!|<%lOOfaQ4{f`!|<p!u`$pf0QH!0GK$!|;;t!#9`0n!|23s!|]$!|2:w!|2:w!|2$v!|2B<~f\!|2-]!#9?,~!|/z!|&$f|!x^,{fzfyf6!~4$w!|++!|&5i!|+&sOOfhQ22fg!|+AB!|1$!|+&E!|+$f!|+1f!|+:D!|+3D!|+'C!|+~!|+06!|+&!0~>%!vL,!#P1%!|++9!|++7!{j+!|+%zO2SI8O2SI9!#9b'1Ifz!|+&:O2SI!'ew%!|&5faQI9!|+%kOOf`Q4{f_!#9Bp!$c|-v!#@Dv!vZ9f6fpf5fo!z$+!ur6!z$&!up%22f!'lO=fyfzQ2wf|!yw$^!yw1^!#SV6!'R]/f{!t8$z!yn~!yn0<!#Q/6!s+5:Q6w!#P8$I!2R~1Ifr!yW&>O!#Sd/yO4Q>!#Q_&Hm!s\0<_!sR$!%<@$SI?Q=v!t>1GQ=kQ;eO4SI@!#S\+!#fI1!{=%rO2SIA!{Y%B!#R8,!sO-!#ZR$!sK'C!#kw0ID!#T,;=sQ;YO4SIE!#UM+HV!1gb,:QIB!sr+SIFQ=n!v\95!v\'GQ;{Q;\O4SIH!#TD+H@!$fI,!$~_$!sT$!%wp+XQHMfWQ24fV!#l,+xQ!%4c1!uB/!t\/!t:5!%#O,IJ!&3I+!$4u,!$qO,IKO2SIL!tN2O7Q!%4+1HM!%4+&SIMQF4Q!%38UI!#ku3s!yv&N!yv0H@O4!uW-!0J&3<k!#Z\+!$/:$SIOQ=b!tA1G!xR,P!y~-!4l|6sO2SIQ!yY%!/7#9!y~&!sK&S!y~2T!y~=_!|=$SIU!|@0!#r_+:QIR!y~-V!|>3I=!|>,W!xY-IQ;`!%5+-YQIL!2&2$W!#l85!$k:5vQI<Q!y7$!xm4!$>NB!$Uy7!$>N9!s%+!$k2-SIX!s3/Y!s3,!s$9SIZ!$>]%I!$z6$I[!$>];!st$!%4r8IXO!%4r;!t~'!%4j3I\!$>~%I!%Q5$I]O4SI^!}S&!v_$!$>~-IC!%4e$I_Q4{QFa!$>21I`!|y5!$>2-I[O2SIaO!$>20ILO2QIa!}4$b!$>5/I[!$ky'Ic!$>88!tz$O4O2SIdO!$>8,!sa$Id!sa$e!$>;8!{?/!zY/!zH5!$g=,Yf0!zG;!$>,&I_!$=l%IL!$>,+I]O3O3SIf!sB,;}O3SIg!$>31I`Q@|QI_QIKQ4zQF`!$>3%I]QFMQFe!$={&I_Q!$={4IS!wf$!$={;!~H&!~w%uO2SIhO2!%Lq%!$>6,z!#@Tv!#GE$x!#@T+!#@e$6ftf5fs!#@T'!#Yl0!#@\$!#@T$oOOfdQ22f!'uD=f}f~!#GP%AO1O3fb!#@W0b!#GP9@!#GP2@!tA$~!#@]~!#@]-i!#9WD!#6Q';d!#<T%j!#9h2v!#9h%k!#9h0mO4Q=!,t?1:Q:!sH%SIl!#9y2H~!#9y,y!#7a$mQ>!&#[3=nQHIO4SIn!#9y+!#BE1!z$%vO2SIo!#9T$!$Xm'!#9y7!sK&!1A`I=vQHVO4SIr!#;g+II!#oQ,:QIp!#m},\!vo:!-b?%IsQ>2QH@O4SIt!~b,IGQ=s!~b/\Q!$E6&!#5[7uf[Q24f!21g,O4i3o2K8pB113o!$E86!}O0tO2SIv!}O+SI!%~T$Q=Q!#f~&@!$D3%EmO2SIxO3SIydSIzQIy!$EC%Ix!{F$!$EC5!t90wO2SI{O2SI|!w@%}f0O2SI~!$EY02@!$EY6!wm$2@O2SJ0!$EY-I}!tJ/f!0}%$SJ1!sz-SJ2f0QI|Q4UQI|g04=<SJ3!xq${Q4V!to$!$Em,y!$Em-wO2SJ4O1SJ5O!$Em0y!$Em5J!4eb$J6!$EmEyO!$Em&yO!s<$!$Em?y!tA'!$Em'!1l6$<QJ5Q2aQJ4O!$EmJJ4QJ4!sn&!u#$<O<fZO4SJ7QJ6Q3`fz!$Ep-zO1O2SJ8!$Es/yO2SJ9O2SJ:!$Ev/J9O!$Ev0!sK%;QJ9!$Ev,J9!$Ev-J;!$Ev'SJ<!,I<-fz!s;%!3Ts$!$-iX!$-1Ib!$,vG!$,k+gO!$,`-J>pB213!&bM$!$Es1Q!vu0J8QJ:QJ<Q!uK%11QHa!$,1XHb!$'nIH!/s4-\f0f|f^O!#u5%!u,<4O2SJ?!}=/I|!|i&!/Us$QH6QH7!/C>%yQH|O2SJAQ2@f1O3SJBQ2iQ!s6$O2g04>fSJCfzg04@YSJDfzQ@n!'#f$2i!s3'1OQ@nfzO2SJE!sB+{!sB/{!s0+!t<$Ff0Q2if|!sI$g04A@SJG!sG&}!s8%_SJ!/UU%Q!1oC$Q!/F:$OQ2@!#4J/}O2SJIO2SJJO2SJKg04B:SJLf}!,2T%!#{D}@nO2SJM!$nw&!&xuXAgQ3bO!0#cCAg!#|AF;!/Ke'JNO7O8SJO!&07G!3B?&2if0!x#&!$Oh/1!/Jr$Q1NQAkQ1Of2!'#C+000SJP!zi/!s+$!5s`$f~Q1SO2f~f1f`!&xI+O3QJK!wg;!|l$3a!3kS/JQ!w|`!%-}$!/54+JR!&4RcA!%/t+SJS!su,b!&4JI!3FR'O!#<#$2SJTQ2if!%/_$f!,ri:^f0Q9!#=5/p!1NU%JUO2SJVf1f5!w/'!s+$e!#Do$3=f0O1QJF!{{vJM!,v{/SJW!v-+JW!#5DF!~Z%!u{$X!s3&!$U,'!#5U'~!s:%!uO%!uG'!&~n2=!s'$pB213KQJE!ucY!u6-!sH:!$-h-<!sj;HuO7SJY!y#E!vb$X!xl%!$-_$N!u|&!}'$Of!$}C&!y'5f0f|f1f@O3!xa1!#Mq&1Q2;fzO!%6^&!#Gh%8O2SJZ!}>$!~G0QJZ!&A?$JZ!#IT+!sp/{!sp32O2SJ[!sp7[!sp&[!sp&!#z++A!#p{yBp!#z1,!#PQ+}f|f{f6fzf5fy!#PQ't!#z15!#PQ$uOOfjQ22fi!#q%@Dp!1-H$wp!1qB$O3fh!#PW0h!#PW9!+BD21!+BD&1E!#PZ~!#PZ+!#PWD!1dp&!#PF+!1>l%J\O!#PF-IjO4!1X]+=!0RP3=E!y_,I!$P#$J]Q=!,nq0!1k^'tO2SJ^QIlO4SJ_!#P?+>!,qF5!#?2$`!#E@$!0_<9!zc%J`O2SJb!u-+!#P?A!tY%uO2SJcQIsO4Q!1gh'=l!#P-,:QJa!#PF,~!sn0=`Q>HQI!0RK/=gQ=|!%OO+JdO4fbQ4{faQ24f`!#Oq-!'B>&!#A4&!}&%JJ!|w6!#AD-~O2SJeO2SJ!3lI%Jf!#v0&Jgf>QJVQEmfc!#8QY!#@$\A!3P=74_!#8jGNQG{!#@$$!#FF$h!#4B$4d!$=^$!uV%!#5j0!#;f2AO2SJiO2SJj!#9;+!#Rc%!vy&VO!'s&$G!s:,!%Ec,JjO2SJkO2f!%E?'!2,],!sd%!2,^2!sz&!#Mk'!s<-SJlQJV!#Mp-V!#QJ,!#Mu%!/Yy+!$lr$Jk!3XW8!3XE;O!3k7'!,_,-!3XK'!3Y-=!4X7$!,^k3!,^o/!4/FsMQ!3W|?!#BoB!4$U-!3XN_BI!0IE1!tH?!4@'%!4@?&!4F@/!&QZM!3XY;f2Q!3XL%!$F4%!$DE'Jm!3X\+QAkf4!yP+9T!{#%!,WU-!#Dw3!3Xn22i!|C&>MO2SJn!|f$!{40nO2QJn!4-/0i3p2z!,TM$!6Ti$}!-%?%@!0Gq$fYfTf_fWfVO:i3q2Q8pB013qi3r2MC!s2$r!'=_6!#^j$i3s1!#RI$!%MJ$o!t1$!s2-!s8,013o!#RR%I!%LW$Q!#^$:I~!%MV0!#]N/J0!%MV-!#];-J1!s]-SJo!#]1$!#Sr,J!-88$!x+&1!$ON'2!%O5%J!#MC&pQ1Of0!+Qf$!sI%4!sI$SJ!$Ob&Jq!$Ow$3O!$tL+Cm!$tLC!-78&Jr!tS&J!6s#$!-78&JsQJB!#SK%JAO!%jj/!w{$QI!/%z7!#:v0!#<O$I5!#>D-!#;l2!sJ&1O2QI!&,s$Jt!#;i25G!#;i&SJu!#>&+=g!sd'3O2SJ!#xZ'!#=p0J[!#=eJ!#?6%QJ!&U;&>0!#i_,:QJv!#=[,!-rd0=tQ=\QI!$ml/IjQ=b!#=[,wO4faQFa!$;U$_!#y7'FhQ!%lv7!u~/!um2Jv!%\V/JwO4SJxfaQFl!t+2O7QFnQFoQ!%k0C!#BK-!#B01Ja!$js/!#?u%Fl!#?u4!#Dd$!#|26!yL+!tv9QFyQ!%eG'!sI$!$>v&!uA0~QG0Q!%c{@!u>A!vU0!u>$f0!u=;WQ!%cb$!%cN&JLf{QJDQ3rf{!#]U&!s3'1Of{Q3rO2SJy!sB/|!sB%!1_F$Q1Of}!sL&z!#6H$3rf}O2QJG!#XQ$!sL$!#]g-~!#CY+f!#X\$gQJCf~g04DMQ1yQJeO2QH]Q!#fL$JUO!&jN&JjO!&j531y!sH%!4te'JU!#ep$!#@]&1yQ!&jE$Ji!sg$Q77!s[$!&#g$!&jE,!s;&!#g;&i!#@-'!/u?%yQ=pO2SJ{!#E4%{!s6$O!&jM,!sI&Q2iQ=p!#gT%NQ2iQ>M!sh&!#9V$!v`%QJ|!&jU3!sI&!u1&>M!uA$!s4&!#C]1DO2SJ}O!&jm21yQ!s<%!v'%}!sh07!sh0EO2SJ~O2Q1yO!&j{01yQJ~O2SK0eQK!,mV,!-1~4!$m^+!-Qn+SK!sP'K!$nh:i!4'_-!4-42!#mC$@O2SK2Q8iO3!432%!t,+3!t,'3Q!,{d1!-4H'!43@$iO!4-r3H`g04E>SK4Q!#D^/!tI%!3H1$!s:0K!4/C$!4,y21{O1O2!41},!s],kQCc!#EQ4!u+5!vEDH`!s/&!04B%!vP6M!vY6!$-W/5Q@!%QN,O2!w?%!sU/EyO2!-7V'!u-+!#Fy2!s$/!&ppd!$r:C!-34-K5!#EeH!/s0$!$w_+K6!,~c[!tA-Ce!4k&x!$tp$!-6?+!#_9A!srF!4-v'!vEE!-7`,!-&%]Hb!u+C!4/nF!$xE,!-']^!'h|8K5!4kvJHZ!-'v2@AQ8~!/~PS!vI:[!s_D!#VF?@Q3J!vF,!sr+90O8!0>=a;!#r3$E!#r$I!#mT,!#f\$!-$@XQ!#9J'!#:9$@B!#:G,f3Q1yO3SK!6y=%!sJ&Hc!sJ%;R!s=&2i!#[A%2!#;M$!#<]&!s;%3O2SK8!+j|$Of5!#<Z0!#={$K8!#={,f6O2Q2if6!sf&4O2SK9!sZ-!tT%K9!tT%!4h#1!#?M'!sc%5O2f6O2f7!#?J,!#@a'!sI%6O2O2Q9C!#@`/!#Av$!58v%2@f!to,@n!s3%Of8!#j/8!s+G!&}^5!#>R0GO2SK:O2!#?T%K:O2!s=$f2f3!2X~%7f8f<O!/zJ$!-%0&@np!1ik$!#fc&!tq&!&~2It!0?k$!#SR$t!#DC%!#Uf+!#`=2!#ugE!#6C9bQJS!{JP3M!#u%K!#Wk2Nf1Q!#`>$!x8$1O2f4!wU:!#W0+9<!#m^/jO2QJjf1f6O!-+&$!#u,7zQ!#cZWJN!~%,N!#tXH!3%m%SK;!#Z0$3r!#b\2p+01@!#t[Ty!$$@[!u</!#~/PK;Q!#}R<}!#}R$}f1f_!#yI2Q!#rt2!$&~,!#TJ%!sH/|!sH2bO!#rn,B!#rnyCp!#rs0!#rq+!$wI$6f{f5fz!#rq'u!#rs5!#rq$vOOfkQ22f!,6=@!2<`%!#rq%HO1O3f!,6:0f!,6791G!#rq2G!#rq&F!#rq~!#rqN!2]=2If}!#59%!#[P,=g!#or-=`!#rn3H!#rn,I!#Yk$!'TZ1GQ!#q-&!#Xk+!$Dm0JIO2O2SK<!&6V;!s+&PQ>4!#tQ4!$E;+:QK<!#[D,!#tD0>3!#\&'!#[D'>0Q=\!$C,-cQ4{fbQ24fa!#qv:~!{b2VO2f?!&7A%dQ!&4{+pQ!&4%&!zq$!#do%ZfUf`fXfWO:pB013!'nm$r!'~r>213!&3V,p!#dhE!'wQ9!sJ%o!sr,i3u2TL!s2$u!s+%i3v3SZ!'rI$v!%Vx%HS!'r=6!s+$l!tV-l!s81013lQ!#d>$Gm!#da$!%c_:Gr!&4p1!%cC-Gs!#f@-!%c0-Gt!&4p/fiQ!%\+,H!#f]$QJrQJsQH8Q1OQ1sfk!%Yp&g04EgSK!zA';zO2SK>Q74O2SK?!zZ$!&z3/HxQH!5rr/SK@!%0O'!uI%;!%^j$!&@a,Hxf!4==/SKAQ!s]+!5tj0HxQ!3Q50SKBO!5tb&K>O2SKCQ4UQ;zQ4VQ;z!$Fi/n!$Fi$:|O1SKDO!$F_0n!$F_/:}O3SKE!$FWEnO!$FW&n!$FWEn!t9'!$FW'!/kd$<QKDQ2a!tj$!3|oJ|Q:!37=&:|!$FW%OO4QKEQ3`!3O6$!$FT&oO!%eF2nO2SKF!#wf/WQKFO!$FN0KFO2SKGQKF!#w\,KF!$FN-KGQ!-ha6foO2SKHO2SKI!73&=!$6@`Hs!$6@0KJ!#M#C!735a!#NL$K!#SuG@K!$H:1!#E#JSKK!$;,+1!,zm%Nf!'t>%!#by'1I!$58%SKL!#bZ$KL!$Hy%!#ED:SKMf!74%/qO2fqf5fS!#@x-!$IP8!%d+,!}B+K!/h#-2QKB!5~>2!sJ%!5~>%!sE/K?!s5&4jg04GUSKNQK>Q7EO3SKOg04HASKP!s9$3!tH-KOQKB!%eN1H?Q!%\{$h!%\{2!&1<O!$fH'!6L55K!&S,4KR!$h$%K!34-$KSQ7NQKN!&1K5!sd$2O3Q6M!5xy$KT!#p1/!%`n4!%`]=!#>P$K@!#re,Q;{QHJO4!%^`7!%^c$RO1SK!&f_+2SKV!%^h4!$gv-KSO2SK!&08&!%^{'hO2QKW!&#&2KS!&#&@!uf$O4O2SK!7P6%!$gp$!s^$KX!&12D!%^T-!%^C1H!4Lk8!#57$!6=50SKZ!w/4!%^53!&12%=kQ!%]A'KV!%]A=jQKNQHB!5u<$K@!'7G071QHFQ4KQ!65g-2MO1SK[Q!65j$K[!yU%\O2SK]O2SK^Q!#<E376fn!sP%2SK_!#<?0fmQ!#<>176f0!sT&Q!sT+!61z2fm!sw+`!#<0'HFO2SKaQ4UfmQ4Vfm!#<-/o!#<-%~O1SKb!#<-1o!#<-/;0O3SKc!#<-Eo!#<-'oO!#<-Do!t9'!#<-'o!#<-&bQ2a!tj$!#<-J~Q:~!#<-&~!#<-%PO4QKcQ3`!%?d$!#<-&p!#<-,KH!#;|2H!#;S+IQKH!#;q-H!#;q/I!#;q8pO2SKdO2SKeQ11QGzQG}f0frfTO2!#7<S76QKa!xl+`O!66O4KaQK]!sE4K^!s5&!5}N$HFQ!66E'K\O3SKfO3SKgQ7GQHFQK\!#7;-gQK`!#7;/r!$oLv!#Q[%!#R-+!#Qd$6flf5fk!#R-'!%]P4]!#R-%gOOf\Q22!$gk$!$oL9ufvQ2wfxO1!,\o-!,\c3fw!%;Q12!%;Q'!#Qk~!#Qk$!#4^$!#4|F!#5q6QHxQH!5o;-KhO2SKi!#9H-!#5U%SKj!#5X8Q!&TiP!s>12O!#<0$k!#<C4l!s95m!#<V&m!#6#$nQ!66Q:!sd$!$}X,!sA/!&-U$3QK\O4SKo!%tP6!#9ZNK_!$0U3!vI&!#<n2>Q!#<f0p!#9B3!#<f0nO2SKq!#<f1KVO2QKq!#<f3n!#<fAo!#<f'r!#<f/nO1QKr!#<f>!%ax4!%ag=!ys3!141-KsO2SK!0@e/=sQHnO4SKuO4fUQKp!%aO4!#<M,7CQKYQKfO3QK_!'X^14J1Q1vQKiO2SKv!tS$!#;~1Q1uQ77QKs!'fZ$2SKwO2SKx!#QK1Kh!#<34!sa%f0!s`&O2Q!s]+!6G73!t4&h!sR+SKy!#QN+!tm$zQ4UQKhg04K^SK{!}9-Q4VQHO!#<Y/p!#<Y$KFO1SK|!#<Y1p!#<Y/KGO3SK}!#<YEp!#<Y'pO!#<YDp!t9'!#<Y'p!#<Y&|Q2a!tj$!#<YIKFQK!3Wo$1QKF!#<Y%QO4SK~QK}Q3`fq!#<\-q!yO$L0!#<_&dO2SL!7n80Kd!#<D+eQKd!#<b-d!#<b/e!#<b'SL!#<e&;SO2SL3!sF$KQ!#M&2sO2fsf7fU!#M&DQ!u70L0QL1QL2Q!t%%9X!s_<4!#=M6!yZ&!64%%L!#MJ%y!#=X5!$yi%vO2Q!sM6Kv!s5&!|K%!|-%3SL5g04MK!|>'!tN+L5QKy!#=T/sQHe!~Y1!%nb,!%nQ1H!/k1976fo!#?l%!#HR0L6Q24Q!~Y;!#9N<!%8\7!%8V6!3=i,L7!#9E3L!3=|3SL!3=l&L!3=l$L:Q6i!#9X+!#O0-L!3=j31P!&Oi-!t?$2O3Q><O4SL;!#9]/!up%!#6QOKx!#665!vX$!#OM5!s%$F]O1SL<O1SL!&j'+2SL>!#6b3!#9m/L:O2SL?!#9m2pO2QL?!#9m2L!3>%A!un$O4O2SL@!#9m-!s^$L@O!'lRU!%Ic1HwO!#kE-;e!%tX-!&0l2eQ<P!#kE+!&o+%>!'=R05G!%uo&!{D-!&0~0H!%+e$!{T;p!#Me&LA!{W2B!#km;!%I-&L!&53-@Q;!&[H'!%xh1HV!%xh'LD!%w#,YQ:!$JP'LE!y8$VQL>!4~Y$T!#<E;1vQKtO3QKx!#Ql0K=QKx!#fb$LFQ1!#fb5!5'B$!#4_$Hy!#<I&L!5fZ%!#[Y,SLH!#<X177QK!6>y&!#<`&KAQ!sN+!#fn3!sW%!t#5!7\V+KxO2SLJQ7BQKwO1!#]=4L!,bL,O2QLI!#]=5LJ!#]=&!sE/LF!s5&!#U>$Kx!#]8$LKQKP!s4$!#]3-LKQLI!#6H/t!#Lvv!#wW%!#Lv+!#w`$6fnf5fm!#Lv'h!&'L5!#Lv$iOOf^Q22f!-MI=fwfxQ2wfzO1O3f\!#wu0\!%Vr6y!#M#/y!t8$x!#M#~!#M#3!|x5!|g5!}u8LGO2SLL!}n-SLMQ=_Q!|[=!#b:E!#:D->QE!%K3/SL!'G{3SLO!#9~&O!#9~$P!#b0/!%Jo-!sd$2O3QE^!#b0$LQ!#9a0!v$-!u@%!s2&!#3<3!v-2L!0&T0!ur$!#9a2>Q!#9Q0R!#3n3!#9Q0PO2SLS!#9Q1L>O2QLS!#9Q3P!#9QAQ!#9Q'T!#9Q/PO1QLT!#9QV!%U>2If!7sn$SL!'s?0;Y!#77-!&202eQ;T!#9[+!'}~%LV!%Z\3!%ZK+LW!%Ut,!&2H0!$85$q!ss%SL!#Tu976fq!#9k'!#cp1LZ!#9k;!%U+%!#;v/;!0LX9!#83+xQL!6^l,!#8@'!$\>0SL\!#<G2Hm!&38'L!&|e,;y!#;++!y}$WQLR!'XL$U!#e<;LL!#e<$LH!#Om2O:QLA!#e>/!#e6'1!'B_1>Q!8_V-SL!&lC%SL_O2SL`O2SLa!uw$!#;:24@Q1<Q!w/$K[O2SLbO2SLcO!&+M-=!sU4AO2SLd!wm+!'{,%1=QLeQLe!#9~6dQL`!#9~$!sE-La!s5&4jg04PhSLfQLA!#`1+L_O3SLgO3SLhg04QTQLAQL_!#:;-hQLe!#:;/u!#:;v!&$&8f6fof5f!-j%'!&#K6!#:;%!&#=$22f!-iZ=fxfyQ2wf{O1O3f!-iN0f!-iK6fz!#:;/z!t8$y!#:;~!#:;4!}H-!|5/!{|5!}@8!#A?$L!1eG%L!1cy-LjO2SLk!~_2l!|c9!#`GW!s/2>QL!&vW,SLmO!#:i3n!s95o!#:|&o!|~%pQ7NQLf!#`;5!sd$!#`V8!t:$2O3QL_O4SLq!#`V5!#6s-!#6b1!#6H4Lc!#`V3!vX&!#;<2!#;?$<O1SLr!uM+2SLs!#4d3!#;D0pO2SLt!#;D2RO2QLt!#;D3p!#;DA!238'Lu!#;D/pO1QLu!#;DD!%o}-!%ol1IB!&UC;!%nj=!#8{:I>!#8{5vO2SLw!#R0/!%md<!{l?v!#J,1SLxO2SLy!{i2zO4fXQLs!%d$3!#9N-LfQLYQLgO3QLc!#9N2SDQLcQLkO2SL{!tU$!#8d-g04U1SL|!uj&!#8@$!#=2'r!#XM+!#8~$}!u+%!tz%~O2SM0!#M24Lb!#M21!#Ex%|f0!#L\%L!25j&!se+!8'9%QLj!s]5!sz$}!5]-$0!s]3!#:Q-!sQ&b!ts&j!wy$M1!#M{'!u{$M2Q4UQLjQK{Q!#42+g04UO!#4J$!#cK/s!#cK$;SO1SM3!#cK1s!#cK/L3O3SM4!#cKEs!#cK'sO!#cKDs!t9'!#cK'!4L0$<QM3Q2a!tj$!#cKI;SQ;S!sn&;S!#cK%TO4SM5QM4Q3`ft!#cK-t!zW$M6!$64/sO2SM7O2SM8!#cU/M7!#>V%!$67&!sK%9QM7!#c`,M7!#c`-M9!#c`+M:!#yG/t!s;%!4S>$!%U_X8q!$_fApQ3J!%U_J8@Q1OQ7=!%U_1!#dM;3Q!vr0M6QM8QM:Q!uH%!#e-C!zo&cO2SM<Q7BQLb!#Ul3L|QM<QM!|X&1O3SM=eQM=!#BO'{!s<$!#BO%W=SM>!~i&3SM?g04Wi!~y'!t$+M?QM1!#BA/vQ!&%D1!#7#@!#5J7L}O2SM@!#:F4!#559!#dqB!#=x4!s%$!7H35MA!s95B!#=\%M!+&/$MCQ6iQM>!#=A5!sd$2O3Q6jQ6kO4SMD!#=D5!v/PM0!u|;!#=D2>Q!#=</ME!%uT@MCO2SM!'K~2LsO2QM!'K~3MC!#=<@M!+&q'M!'K~/!s^$M!'K~E!&#;-!&#&1IR!#=<<!%~$<!#=<;N!#=<4MHO2SM!0X'/!%v}=!t18!#=<$MH!#=<2MJO!#P</MKO4SMLO4fYQME!&#'<4jQM>QM@QLyO3QM0!#c406VQM0QLwO2SMMQ!#=:2Q1eQ!#=8:s!#=80!t}%MJO2SMNQM!7YJ$MO!#=:&SM!5X-3L~!#3r&!tL$!&''$MRQ!sP8Lv!sE%SQMP!#<h%MS!#Ou'MSQMSO3eQMRQ6^QLvQL~!#3a$!si'!t8%!{i$!t8'TQ6GQL~!s6%!#44'T!sp&!s5&M!s5&!'Cl$!vI%3SMUQ6a!vW'!sb,UQMS!#4p/w!#P3v!&Gv8f6fqf5fp!#P3'!&G65!#P3%!&G4$22f!-|Z=fzf{Q2wf}O1O3f_!#P30_!#P36!-QN/f|!t8${!#P3~!#P33!~^G!}%8MNO2SMV!#G#0MWQ24Q!|o;!#viQ!s8/!s>->6!#8l-X!#9#4!&023SM!&/z&M!&/z$M[Q!7ZB-!#vn-MY!#Op;M!&/z&><O4SM\!#9R/!up%!#5tOM!4,g0vQMKO!&4N$Gf!#4I3!#930[O2SM]!#931MEO2QM]!#933[!#93A!++,'M^!#93/[O1QM^!#cgW!&#+1Ift!#cg$M_O!#cg-HI!#8:/!5n33<l!#cg+;e!vE%!0ub3!&9-%!zs-!#w`0I!#vD=!#7N:t!#7N6!#t42xQM_!#:l5`!#9{3aO2SM!%W=K!&#\%!&=m/=k!#wF'!&=R0II!&=R&!#;n,V!#<y;Ma!tT2O4fZQGffYQ24fX!#;P867QMVQMIO3QMO!'$T0M!8p4'<!#LU$SMcg04YXfsQ7sQIN!v&&OQ1WQIN!2/v3f!3vx$SM!6Ea$SMeO!%;<3M_!sk%!+~K'M!6Fg0M!6Fg'MeO!%;+/M!6F_8Ik!t;&fO2SMgQ2iQM!6FX4!sL&!2/_4f!4n>%Mh!sm&i!uX%MiQ!%;%2!sI&!2/F1fx!sg&!6E|%!%:s0!s<'!+~b-H!#Tw%H}O!%:[0!s?&SMkeQM!6FN0!%8|1!0Fr/!'~9$Ml!sE-U!s/&Cc!6B\4{!%6w/9s!%9//a!sV&!%8R'O!07-,Ml!07h6!08<,!06pF!,$j\!06IC!6w7H!06IO!,%MD!$a&D!%2?9E5!,skEQ!ujCKJ!$ahA!8V2,54!,&w'O!4_X\^SMm!zZ0!00I-K!00I,4!00I1!$b'$2!#W#&f4!,'9$!,s~,f7Q1Of4!,~u&!~E&s!%/p+!u8$!%,UD!%,C1!$bZ%Mn!$<V0{!%,C$I4!}E%77!s1'f{f5f6f?fHf]O!6kE$!0/O'sf!7HX$fz!t[&!%,?G!s8$k!wD$!#GO%cQMOO!+/b3tO1O!'0Q,y!#Gcv!4^s%!#Gc+!#q%$6fsf5fr!#Gc'!&BI4!/N,%fnOOfcQ22f!/<A=f|f}!$}#%@O1O3f!/Ms0f!/Mp6f~!#Gf/~!t;$}!$|v~!$|vNI!+>p0MdO!#A2/V!#=d-I!$8P4n!#A2,Y!#>:$!1{,3!#>j&!#A2'!$#A1!&H`%!#>J7!#A2:u!#A2Id!#A23!#:m%!#A/+o!sn&!#A+E!&D,%!#D</=s!#A+'!#C|0Il!#C|+!#A+'m!'C1,!#A+1oO!#A+3[QGf!'P1$Y!zM-!'1T%g04[RftQ7s!#?d'!#>|$M_!#@Q$Mg!#@43!#?R&!#@4&Ik!#@4/!#?5%O2QMf!#@40!#?O'!#@4,M!%TK%Mi!#?~3!#?:'!#?~0!#>u%SMp!#?t%p!#?t4!#?@3~!#?@'!#?j0!s<'!#?j-I!2H}$QI:!#?j1!s?&SMqeQMqQMmQ!#652|!#65$J\!#65'!s1&f|f5f6f@fIf^!#654!%Z7'!#65U!#4s&!~g$tO1Q3z!#3D$!t+&!+DK45Q4!&Wv2Mr!#6`,O!s2&Q1JQ7:O1SMs!x=$1O!%WT&!sQ+!$=O+!tW2u!tW4!t1%u!t1-uO1Q!t%6u!t%3!&Sd'!&OU4!&Mv-!&Me1!&MH:!~k;v!~kIIk!~kEt!~kD!&N8=!tz/2<!'%U%!#SD-!#5q&!&N&4!~q9t!~q5\QGf!&N+5!%2A-w!x/:x!x/-x!x/9x!x/5!sj1y!sj-y!sj9y!sj1!&z2'!&uo$!vi/!s+5!&'9'I!1T[-!%jP3!sJ&7O2Q!'@]$!%jJ25G!%jJ+!yo+!&V;&I9!#9dRz!ywJ:!ywEuO!#9dK!&'9&J!&'9-!1U0;!&M9$!z,/>!s~1=lQ=|QIG!%mV/s!&hn,!z;2u!z;5`QGf!&vP$^!z;3!y:-{!y:-{!y:9|!y:2!#g=$!'gQ/<!57l$SMvO2SM!-WX$G!'gy5<!57?$SMxO2SMy!$9-1MwO!'gs<Mv!'gs%Mz!'gs%Mv!#ft-zQ!tF$!#ft'p!1ky$!%DMwD!%DR1!#FF'p!'&W'6f|f5f{!#FI'v!%DR5!#FI$wOOflQ22fkQ!%DP?!4Xs$!#FO%IO1O3fj!#FO0j!%DP9H!%DP2H!%DP&G!#g@~!#g@9!s+5!4kz2If~!#Wv%{!{=+Q5>Q>0O!%BI,!&8v2eQ=!'aA,IlO4O4SM|Q!4yo2G!%C`&SM}!%DV,!&960JeO2O2SM!4l49!#4&:~!#FhI{!#4&CN0!#4&L=x!%Gc4!#46'!#gC+!$_-0!%Ga0=o!%Ga+!#4p'l!%Fn/!uv/!tl%!tj-SN1O4fdQGf!&iu$b!#kh'!'iC:!w`/!wO2!w<5My!v$4!t?&HM!t?2O7Q!'hb[!5+;2I!~-$!zJ%N2!zJ0=l!vc/!5&f4=M!zJ-!$_U$!5,e2G!x#+!us,!%Ld0J!$N<$!'hOC=~!|&5!#<q'!#9s3!#Ro&2SN3!y%0!|71=w!%Lq'!y%,t!yo6!s~%!{L5N2!{LCO!#:S3eQHMfdQ24fc!#ga6!#8j:x!'iJ%My!#gt1y!}R'!#:k&!5J7$2SN4Q!'iI$!s:%Q!'fX%!&@%j!#^N@?Q11QMrO2SN5!%B\0N6!#_1LMsO2SN7!$4++!%Btb!%i?,SN8!tWE!'g%S!#?_&f0O2SN9!%^Q$!#?X&!$8V%f!zW$:!&QI$!'g64f0!{$,!&4S$2!'gC0N4QMyO!'gC6!{`-O!3n%0E!#>fy!5>O,p!#?u$!#>f,!&PB-6f~f5f}!#>l'!5>O4o!#>l%yOOfnQ22fm!#>l@!4p%$!#>l%KO1O3fl!#>l0l!#>l9!/^q21!/^q&1I!#>l~!#>l+SN;!#7QE}!#7Q5A!#7Q%<!#7Q0t!#53-!#?S'=OO2QIj!#:\$=Q!58>2G!#6T&SN>!#7G+!#?[1!&/-$SN?!#7JEj!#9&4!58-:!zh%A!#JB1SN@!#9:2=c!#9:&SNA!#7M,`!#8M;!#7M5<!#7MQSNBO4ffQHMfeQ24fd!#^,4!&=u2EQN;!u/0!w7/!v~2N?!u09!}{/!v9&SN!'>s1NDQ24Q!tn;!'=05N!'=0,!v}/!vl5!'=0,NEffQIL!ut4Q!'<L[!5FJ1=^!{#1!52{%=hO!52E,!5Ci-!#?f1!&5q$!veEB!ve'!+/S1N!%Mc,=z!wp,!5@R->3Q>4!$cD-gQIL!'an$e!#=Q5!&=W8!y-$!vm9QI[Q!'7P'!sI$!'7P-N!'7P%NH!'$s7NI!wc6bQIcQ!'6+:!uiM!%fA,gf0!uh;!'6+&NHQIfQ!'5]3NIQ@|!sC$!'5]@NHQ!'5]4NF!'5]H!xR$!5,z$!'5Z2!#8l$!#;<x!4jg2!#;</!#;Y,!0OH$!/hk$1!/hk'!'_l%!5Rs0!#;B$}OOfrQ22fq!#;B@Lp!1iJ$wp+01OO1O3fp!#;B0p!#;B9!/h;21!/h;&1M!#rb~!#rbN!~3+J!4bj%NJ!#;P5E!%pn5wO4Q!5A8'!5Bp1>!$2k$=tO4O4Q?!'5b4a!5Bm$!#3x+!#<n0J~!#3xHE!#3x&K!#R9I{Q=o!#5L/]Q!5PE3Q>!2o@-Q?Y!vO:!3l|%NL!5BP'!#82+cQ=j!~9/jQIu!&kM$h!#:}0!'59B!u]$C!}'-SNM!'%5$!'4nP!sn$F!#Ne$N!vR%O!#G^$P!'4kF!w#$2@O2SNQ!'4k-NOQJ2f0QNNQ4UQNNQ!'4E$!t=+!'4L4p!%z/$Q!3D&-FO2SNRO1SN!5mw5HO!'4U4N!%`o$N!5mwIHO!3D&,HO1O!3D&EH!tM-!$^$&!se'2O<QNSQ2aQN!5mwLNRQN!5mw&N!5mw&hO4SNUQN!5mz&IO!3D60!58r$NV!$^1%=ZO2SNW!$^#%=[!#lg&Y!sC,XQ=!9bD-=!9bD/NX!$]w+NY!$]w-!t;%!s>$ZQ11Q!'2o?!u$3NVQNWQNYQ!sb$!%mo\!#Pw8N6!',/0N!'#~QNQN9f1O2QN:!$/u3!9xE%!zn%K!#i#%!s5,f>O!&z,,!'3n;N[!|@/N!4xP%N\!'3n6!t&%!y\$SN]!'3u&N^Q2iQ!s6$O2f^!sR0!xr&_QEmfl!&S,%!s@0`!&S7+!s>+Q!&S>8!sF%J!&p|+!s6'O2SNaO!&SW&!s=-!#~J+SNb!&Sa%!s\0c!$eG%!s;-!z:&!&Sr'!vn+O2SNd!#~x$Nd!s=/O!#TD%SNe!&T'%!sZ0fQ2i!wk-!&>]-!s;$LO1!t90L!s]%gO2Q1OQNg!$#Q/SNh!&TM%!sS0i!va0L!va&!s;&!vL/M!uY%!3Hp+Nj!&T[%!sF-SNk!sv0M!sv2!tN-N!sv%!&Tf'SNl!t>0!sF$SNm!s^3O!s>%n!5w35!&Q86g04]ESNo!sF$!,5e$!#gE+pO2Q!&SL%!$AI$!1aL'T!&T&'!$AY,2r!7Z'1!&Qi2>Q1!'b7$2SNq!$A;'O!&RT,T!7ak&2}O2SNr!u&&!s/+!+FN8J!$S?05!$SK0]!$Rw2!tQ's!sl&!ut$g04]!&'J$6g04^!#:f$pQ16!v5'WO2O4O3O2SNt!&TZ1!sl%!su'8aQ!1Tw$!sE1q!vD'y!$EA'!sE8{!vr4y!vr,y!uo0MrO!&U-1!ss5!1VR&O!$EG+!vj39r!+IU6O!&U_iCe!#7J'!&T]]!sl-BK!&T]x!$Ft$!&W;+Nu!#cs_!$Gk%!&T`+NO!8Bj~!'=U,Nv!u/D!1ieBx!sx0!&TctCeO6SNw!s{,!&+l?!&Tf38~Q3E!&TfS!#ijD!7bL+Nx!suD!y&V!#kP$!4G>,!yWCJQ!#kB,SNy!tc+4_O!1U`^!1UT93[Q!&T@'CgQC!$>-%Q2i!6tN$2SN!%pn$if4!&R_&!sI+!8=\&N{Q1Nf8Q2if6!1i9$!sI&1GQ11!&TU$!$L<+SN|!#?u1!s\%!&S^/!&U4$!$2_+!#lQ&7O2Q1Of7!#lN%SN}!#?K'!sB,!'/h1!s+G!$M-7!s+$_f0!'0i'1WO2f!#=a&QO1!&SH/CfD!6,J&i3w1rpB213w!s+$ip!$=c?!#N|%3!&<,'!'1#5NaO2!'0|/N`QNbQNcQNeQNfQNhQNiQNjQNkQNlQ!#>e$Nn!sr$!68,+1!%{g'!7\@&!t2-!#p2$~f1!#JV&Jm!#JN&!2Lo+!%{j+!s[&2O!1z:O!#:k-sO2SO0!#:a&t!#?Z/8N!#?Z$2rO3S!$Xw%!#>GP!s%$G<!#>J71O2!#=R+!#;Z'8iO3SO2!#<F9!s?%O3S!#<E;!sQ%!uH5!t8&g!uH/4!sl$!sq6O1!s734!#=>@!'P-$BG!1{mw94Q3R!'43<;6!'3aJ!#={C!#7S@H!&lu/!#:;[!#=xg!3cJ+!8\v$!tZ[!#=KC95!v4E!#=Kh!#=/_8x!1o_R9!7|MC!#;?,!t_@!'9e$4a!tI+!#;i]!1}bYQ!'8b+f2O2!'9n$Nf5!':+&Cg!#;N+!&}'+!#<E,6O2f9!#;z'!#<;$;Q2if7!#<;/!#;}67O2f8!#;}0!8Py-N!8:D&9DQ3z!sL'!#;Y]!1~DBW!/Wi,W!s0%!8Td/!u~$1f4O3f3f4!#<7%SO1f1f2f5f7f8f9fEfFO?!#<7&x2z!#;~$xp!$Ru+!#<DH!&Vv$IO1f@O6fbf]fhf`f_O!7v_$!'<&HNM!&SL$!#e<:NP!&Th0!#de/NQ!&Th-NOQJo!#dR$!#[o,N\!&TU-N^Q!&YK$N]!'0=%!#pe&M!#pey!2>@2!#pe/!2>I-6p+01!0K5$1!0K5-!+Qj,!#ps/3!#oJ&BOOfvQ22fu!#pn@Pp!1l/$wp!y&%O3ft!#pn0t!#pn9R!#pn2!0Jc&1Q!#pn~!#pnW=!3F{5!w%%I!#pk4>IO4Q?U!sj4x!sj5>!21m$=w!#nk$!63Y3?YQ=}!#py-!#r?1!&s4'I!tR'!#os0!sL%N!%$f+!#pqA?HQ=]O4Q?!-ma1:Q>4!u4%!62x+!#q#'h!#q#/!+#_9=~!sf%>LQ=!2ub/NLQ={!#p|-nQFa!$4@$l!#p|/!&WXw!'jq$!&|bK!#P}-!'jARJTQJm!'j0BNaf1f<!'my+!#5KF!&deJ!$SE%N3!&dF6i3y2Q1!sw$yi3z2SB!s2$z!/f$'!&f`5!/b~&!'Lk>!t+$!/^:,MbQM`O2!/Y0@!s-I!s+$!&fIA!v::!sJ%!v:$!ti,4!%1}$!ti6!,uHA!t3:j!t3'!s4$ci3{5TAILI!s5${i3|2WM!s2$|i3}2M!/]n$}i3~3AC!&iA$~i403RECpB214!%OK$!8&W$f!s+$g!s+$h!s+$!+\h$j!s+$k!s+$l!s+$!:te~!:teupB0!3i<'f0!$8Q%Vi413RN!t?$41o").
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
          /\ rw_cells bsegs m' (RB + mu) [CB (Z.to_nat (mu' - mu)) (repeat (Z_to_bv 8 0) (Z.to_nat (mu' - mu)))]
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
  /\ u32arr bsegs m' FA (fl ++ fvals au S (Z.to_nat ncnt))
  /\ junk_at m' (FA + 4 * nf2) (mfa' - 4 * nf2)
  /\ get_cls st2 c = mkAClass mu' au2 nf2 mfa' (c_count r)
  /\ (st2 = st1 \/ st2 = put_cls c (get_cls st2 c) st1)
  /\ munch [(bv_unsigned sp - REFILL_STACK, bv_unsigned sp);
            (RB + mu, RB + mu'); (shad (RB + mu), shad (RB + mu) + shlen (mu' - mu));
            (FA + 4 * nf, FA + mfa'); (shad (FA + mfa), shad (FA + mfa) + shlen (mfa' - mfa));
            (al_t L + 2792, al_t L + 2800); (al_t L + 2800, al_t L + 3168);
            (RI, RI + 8); (RI + 16, RI + 56); (RI + 68, RI + 69); (RI + 72, RI + 80);
            (acache_addr L c, acache_addr L c + 4); (CHK, CHK + 4 * n)]%Z m m'
  /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
  /\ rw_cells bsegs m' RI [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m' (RI + 16)
       [C8 (Z_to_bv 64 (nf2 - n)); C8 (Z_to_bv 64 mfa'); C8 (Z_to_bv 64 au2); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu'); C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m' (RI + 68) [C1 (Z_to_bv 8 0)]
  /\ rw_cells bsegs m' (RI + 72) [C8 stn']
  /\ u64arr bsegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat
  /\ rw_cells bsegs m' (al_t L + 2792) [C8 stm']
  /\ rw_cells bsegs m' (acache_addr L c) [C4 (Z_to_bv 64 n); C4 (Z_to_bv 64 (max_cached c)); C8 (Z_to_bv 64 S)]
  /\ u32arr bsegs m' CHK (skipn (Z.to_nat (nf2 - n)) (fl ++ fvals au S (Z.to_nat ncnt)) ++ skipn (Z.to_nat n) chunks0)
  /\ azero m' (shad (RB + mu')) (shlen (K_FREEARR_OFF - mu'))
  /\ azero m' (shad (FA + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ m3_cells L m'.

Lemma refill_tail_spec : forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (rav sp gp tp t0 t1 t2 s0v s1v a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (rax a1x a3x : word)
    (F : bvmap 5 word) fc (m : amem) (L : alayout) (st1 : astate) (c lo cntc : Z) (sj fl chunks0 : list word) (stm stn : word) (fj fr0 : list byte),
  let r := get_cls st1 c in let S := size_of_class c in let n := max_cached c / 2 in let CHK := acache_addr L c + 16 in
  let RB := aregion L c in let FA := afreearr L c in let RI := aregion_info L c in
  let mu := c_mapped_user r in let au := c_allocated_user r in let nf := c_num_freed r in let mfa := c_mapped_free_array r in
  stk bsegs m lo (bv_unsigned sp + -32) -> ATOP <= lo -> lo <= bv_unsigned sp - REFILL_STACK ->
  mem_inv bsegs m -> tp = Z_to_bv 64 ATP ->
  rw_cells bsegs m (bv_unsigned sp + -32) [CB 8 fr0; C8 s1v; C8 s0v; C8 rav] ->
  m3_cells L m ->
  rw_cells bsegs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells bsegs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells bsegs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m (RI + 72) [C8 stn] ->
  u64arr bsegs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells bsegs m (al_t L + 2792) [C8 stm] ->
  u32arr bsegs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells bsegs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  rw_cells bsegs m (acache_addr L c) [C4 (Z_to_bv 64 cntc); C4 (Z_to_bv 64 (max_cached c)); C8 (Z_to_bv 64 S)] ->
  u32arr bsegs m CHK chunks0 -> length chunks0 = 16%nat ->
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
      implS bsegs RNG' (aembed ATOP (KKref k c n st2)) (epostF Q)
            (MS (mkR rav sp gp tp t0' t1' t2' s0v s1v (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc rav) fc None m' (seg_rom bsegs))) ->
  evtF bsegs RNG (fun ms' => implS bsegs RNG (aembed ATOP (gfa_tree st1 c n k (KKref k c n))) (epostF Q) ms')
    (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 (acache_addr L c)) s1v
             (Z_to_bv 64 (al_t L + 208)) (Z_to_bv 64 (max_cached c)) (Z_to_bv 64 AINSTANCE) a3x (Z_to_bv 64 c) a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x42020) fc None m (seg_rom bsegs)).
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
  pose proof (munch_refl [(bv_unsigned sp - REFILL_STACK, bv_unsigned sp)]%Z m) as MUN. pose proof (wmono_refl bsegs m) as WM.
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
  replace (ret_pc (Z_to_bv 64 270400)) with (Z_to_bv 64 270400 : word) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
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
  lazymatch goal with FRM : rw_cells bsegs ?mm (bv_unsigned sp + -32) _, STK : stk bsegs _ lo _ |- _ => release_frame FRM STK (bv_unsigned sp) end.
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
  exists m1, munch ((bv_unsigned sp - REFILL_STACK, bv_unsigned sp) :: ic_W L 1 31)%Z m m1 /\ wmono bsegs m m1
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
  rw_cells bsegs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells bsegs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells bsegs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m (RI + 72) [C8 stn] ->
  u64arr bsegs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells bsegs m (al_t L + 2792) [C8 stm] ->
  u32arr bsegs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells bsegs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  u32arr bsegs m CHK chunks0 -> length chunks0 = 16%nat ->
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
      implS bsegs RNG' (aembed ATOP (KKref k c n st2)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom bsegs))) ->
  (* [comment removed for export] *)
  munch ((bv_unsigned sp - REFILL_STACK, bv_unsigned sp) :: ic_W L 1 31)%Z m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  stk bsegs m1 lo (bv_unsigned sp + -32) ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) [CB 8 fr0; C8 s1; C8 s0; C8 ra] ->
  rw_cells bsegs m1 (acache_addr L c) [C4 (Z_to_bv 64 cntc); C4 (Z_to_bv 64 (max_cached c)); C8 (Z_to_bv 64 S)] ->
  (forall j, 1 <= j <= 31 -> j <> c -> arec_hdr L m1 j (cnt j) (max_cached j) (size_of_class j)) ->
  evtF bsegs RNG (fun ms' => implS bsegs RNG (aembed ATOP (gfa_tree st1 c n k (KKref k c n))) (epostF Q) ms')
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 (acache_addr L c)) s1
             (Z_to_bv 64 (al_t L + 208)) (Z_to_bv 64 (max_cached c)) (Z_to_bv 64 AINSTANCE) a3x (Z_to_bv 64 c) a5x a6x a7x
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3x t4x t5x t6)
        F (Z_to_bv 64 0x42020) fc None m1 (seg_rom bsegs)).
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
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - REFILL_STACK ->
  mem_inv bsegs m -> tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 (al_t L + 208) -> a1 = Z_to_bv 64 (acache_addr L c) -> a2 = Z_to_bv 64 AINSTANCE -> a3 = Z_to_bv 64 c ->
  m3_cells L m ->
  rw_cells bsegs m RI [C8 (Z_to_bv 64 0)] ->
  rw_cells bsegs m (RI + 16)
     [C8 (Z_to_bv 64 nf); C8 (Z_to_bv 64 mfa); C8 (Z_to_bv 64 au); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 mu); C8 (Z_to_bv 64 0)] ->
  rw_cells bsegs m (RI + 68) [C1 (Z_to_bv 8 0)] ->
  rw_cells bsegs m (RI + 72) [C8 stn] ->
  u64arr bsegs m (al_t L + 2800) sj -> length sj = 46%nat ->
  rw_cells bsegs m (al_t L + 2792) [C8 stm] ->
  u32arr bsegs m FA fl -> length fl = Z.to_nat nf -> Forall (fun w : word => bv_unsigned w < 2^31) fl ->
  rw_cells bsegs m (FA + 4 * nf) [CB (Z.to_nat (mfa - 4 * nf)) fj] ->
  u32arr bsegs m CHK chunks0 -> length chunks0 = 16%nat ->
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
      implS bsegs RNG' (aembed ATOP (KKref k c n st2)) (epostF Q)
            (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom bsegs))) ->
  implS bsegs RNG (aembed ATOP (cache_refill_tree st c k)) (epostF Q)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 refill_entry) fc None m (seg_rom bsegs)).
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
  pose proof (munch_refl [(bv_unsigned sp - REFILL_STACK, bv_unsigned sp)]%Z m) as MUN. pose proof (wmono_refl bsegs m) as WM.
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
