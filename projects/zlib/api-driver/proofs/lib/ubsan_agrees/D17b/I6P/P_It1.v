(*                    (P callee kits,          ): I6SF/S_It1 carried to the dsl plain image (Src_zlib_checksum_fuzzer_dsl, AddrP)
   by                  (inflate_table is efl <-> P relocation-only). *)
(* I6SF (       ,           ): the FLUSH side's copy of          , on IK6P (the flush image's table addresses).
   I6S/S_It0 / 3 / 4 / 5 / 6 are shared with the dsl side (I6U/T_It1 .. T_It7), which needs IK6, so they stay on IK6 and
   the flush cone (I6S/S_It7, J6S/Itab6) uses these copies. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.I6P Require Import Base.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK Require Import ZTac ZArr ZArr4. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.IK6P Require Import IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.I6P Require Import P_It0.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_P_It1 () := KReplay.lz_vm "#$Y2I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00I4ELinuxProcessSemantics5Riscv7Prelude4tree00!tY<4list!sF?prod!sF/!tY38positive00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees2IK4ZMem3mem!uH;?!s<25State5Model!tD]TSet!s'$!ur25Peano2le00C56Stdlib6ZArith6BinInt1Z6to_nat!sF<3sub!s}3Logic3and!s~>2leK!xc?1!s`>t!t?82eq!xL>6option00I45stdpp9bitvector;definitions2bv00!tg>N02K!y7F!sKH3C!xtP8m_haltedK!uZC2C:!y?U4D17b3I6P5P_It15pregs!so\4IK6P6ISpecs3cty!zyZ5ZStep6zget_l!t[a5IDefs3kT!zR=3add!zS@!xEH!zx=3mu!u;jA6!snj7!uf@3!#5>^6mem_wr!zJ`:i6p_code_06R_segs!t`\Arr7mem_ar!taX8ZlibSpec6zmodel6ZIface7arr_get!}$e04cntKK!#:\@1!|V\Call5mpost!#9<^8realizes!~-`4zcfg!shbup!#5^<3nat01C!#8s69False_indC4!}\&9micromega;ZifyClasses7rew_iff!~'>ax!sjB5mkrel!#<I<of!#<I64Znat5Nat2Z6inj_le!t5Eapp!sK68ZifyInst@!t8%_!#=b$_eqK!#</:!#4k<8max_spec!#<k8or!#;~-!z{82I!tq5:ZM!uI,!t?$!xy$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol01!zcA2!u]N1!sR66VarMap1t03!sD@!wA7!sD,!w375Tauto8GFormula08I!v1C7!sQ'0C!su;5eK!#Ic/!y=3uni!t\?4kind!u~8!t|36!sJF5!sJF4K!ulL1!xy>5PExpr!sI8!st13Op2!tg8!sp24!sIE2K!w,A!t[J!sMJ3!vkF3!y-<8B!sJ&!sH6!{u-CZ!sT$Checker_sou!yc?bool!#4B>!sF$1!t@A=!t@0!sR6!|S&4f!{>5!#5o$5False00I!#>_d3itc00!#D#f6N_LENS!sqg7N_CODES!tejWORKI!#B}e<Inflate!#MP$codetype00K!t&}1!t&~3!#F1f@InftreesCoverage7it_room!#@0<modulo!xJg:STATE_SIZE!sug9DEXT_ADDR!tkhROM_LO_ALL!v&<4land!#N4hSP!sniG!snjT!snjA0!snj1!snj2!snj3!snj4!snj5!#Cs?!#?pE!uG]!#:,+7cntK_le!#QI_<mpost_stable!#Np78eq_ind_r!#NH<pow!uiE7!#Q#_8two64_eq!ud`:wb!ua&2!sna!vT%refl!sn`6framed!#T9aget!sh`9zget_zupd!#Z{^;zu_lhu_arr'K!#fbC1!#R`74True01C!se@4BvWf!|N`!#]l,DRF_i!#>1$_!y/$_x60!t'mE!t'~RD!t'5!}=E5!xR\Tac9zadd_0_r'!z/`7alookup!#J:A2!t3`5zrd_l!yaA9bv_sign!}9b8zu_opimm!uG=prod01K!#vG?5Instr5aluop01!{H~64!{H~!t'o!{H54!wo`;zu_shift!wr$!wRL3!wR~68!wR~!t'oD!t'n4IK6P4ITac=zsetreg_lemma!#Lw<!w|$!#fI<?!sF%_mul_pow!#3@bu_op!xb~6c!xb~!t'o!xb5c!#>a^:zu_lh_arr'!v|~7!#=V~7!#=V~!t'o!v55!#8C~7!#8C~7!#8CZ4ZMem5zu_sh!vw~7!#7h~7!#7h~78!vw_Bstore_ok_of_!$#R$K!#fK?!#p\/3!#vSA;!#xN%_rev!#QN8!sC%fl!soB6mkapp2!sLB3inj!#wh>7Inj_Z_Z!#x{=8inj_succ!sJ>9is_nonneg!$3BJ>Riscv!sE+8!w;'!#;$_3w!#B#[!#OR$!$'O%_updC8!snU7CatExec6wbytes!v&K6BvBase=Z_to_le_!sc%!u>^5zf!#RTa=!v$'frame!#qbC!#zU%5!sOK7!#5P`disj!$CB;6length!t0_<!~U%!us%!so_>mem_u16_!{E$d!sq_7!sq&!#Ese?!xK'arr_s!$3'X!$3~>len!#8+_!#a>$8!#a>%n!tms!uhq3!$7_Y!ud29!ud$step!#JK<eq_d!$/N36Specif7sum!#z8$!#9L73no!$6_[ZTac;zu_branch_b!#PpF;!sS&cond!$C~a!#@4A!#K:~7!#K:~7c!#4q;4negb!#hf<eqb!#=j'4Bool!s'$>negb_f!$9>$!$8o=6eqb!#h?^Step=mod_small_u!#Wba5zcond!#de73and!$;v96!#l+$!u}6=!u}$tru!u|A7eqb_neq!$,6E!#lP\Call;!#jr$tran!$@+balu!sh`2wb!#an@;bv_un!#ap$".
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac zmem_transport M a bs ::=
  repeat match goal with
  | H : mem_arr ?k ?segs M ?base ?n ?f |- _ =>
      first [ apply (mem_arr_frame segs k M base n f a bs) in H; [|unfold zdisj; zlen_norm; zlia]
            | idtac "WARNING: mem_arr fact dropped at store" a base; clear H ]
  | H : mem_u64 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u64_frame segs M a bs a' e) in H; [|zdisj_tac] | clear H ]
  | H : mem_u32 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u32_frame segs M a bs a' e) in H; [|zdisj_tac] | clear H ]
  | H : mem_u16 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u16_frame segs M a bs a' e) in H; [|zdisj_tac] | clear H ]
  | H : mem_u8 ?segs M ?a' ?e |- _ =>
      first [ apply (mem_u8_frame segs M a bs a' e) in H; [|zdisj_tac] | clear H ]
  | H : mem_is ?segs M ?a' ?bs' |- _ =>
      first [ apply (mem_is_frame segs M a bs a' bs') in H; [|zdisj_tac] | clear H ]
  | H : mem_wr ?segs M ?a' ?len |- _ =>
      apply (mem_wr_frame segs M a bs a' len) in H
  | H : rom_ok M |- _ =>
      first [ apply (rom_ok_frame M a bs) in H; [| zlia | zlen_norm; zlia | unfold ROM_LO, ROM_HI; zdisj_tac]
            | idtac "WARNING: rom_ok dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable ?Fr ?lo ?hi |- _ =>
      first [ apply (HS M a bs) in H; [|zlia|zlen_norm; zlia]
            | idtac "WARNING: framed fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable2 ?Fr _ _ _ _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; zlia]
            | idtac "WARNING: framed2 fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stableL ?Fr _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; in_some_tac]
            | idtac "WARNING: framedL fact dropped at store" a; clear H ]
  | H : rdn ?segs M _ _ = Some _ |- _ => clear H
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Definition A_ITABLE : Z := AddrP.f_inflate_table.   (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma mem_arr2_zero16 : forall M a,
  0 <= a -> a + 32 <= OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.ZStep.two64 ->
  mem_u64 R_segs M a 0 -> mem_u64 R_segs M (a + 8) 0 -> mem_u64 R_segs M (a + 16) 0 -> mem_u64 R_segs M (a + 24) 0 ->
  mem_arr 2 R_segs M a 16 (fun _ => 0).
Proof using.
  intros M a Ha Ha2 H0 H1 H2 H3.
  apply mem_arr_of_elems; [lia | lia | lia | lia |].
  intros i Hi. change (Z.to_nat 2) with 2%nat.
  assert (E : forall b j, mem_u64 R_segs M b 0 -> 0 <= j < 4 -> mem_is R_segs M (b + 2 * j) (Z_to_le_bytes 2 0)).
  { intros b j Hb Hj. unfold mem_u64 in Hb.
    pose proof (mem_is_sub R_segs M b (Z_to_le_bytes 8 0) (2 * j) 2 Hb ltac:(lia) ltac:(cbn; lia)) as X.
    unfold mem_is. cbn [length Z_to_le_bytes]. rewrite X.
    assert (J : j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia.
    destruct J as [-> | [-> | [-> | ->]]]; reflexivity. }
  assert (C : i < 4 \/ (4 <= i < 8) \/ (8 <= i < 12) \/ 12 <= i) by lia.
  destruct C as [C | [C | [C | C]]].
  - apply (E a i H0). lia.
  - replace (a + 2 * i) with (a + 8 + 2 * (i - 4)) by lia. apply (E (a + 8) (i - 4) H1). lia.
  - replace (a + 2 * i) with (a + 16 + 2 * (i - 8)) by lia. apply (E (a + 16) (i - 8) H2). lia.
  - replace (a + 2 * i) with (a + 24 + 2 * (i - 12)) by lia. apply (E (a + 24) (i - 12) H3). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Prologue.

Lemma it_prologue_s : forall Rb l M MD T (sp v1 v4 v5 v8 v9 v10 v11 v12 v13 v14 v15 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z),
  m_halted MD = None ->
  zget_l Rb l kSP = sp -> zget_l Rb l kRA = v1 -> zget_l Rb l kGP = v4 -> zget_l Rb l kTP = v5 ->
  zget_l Rb l kS0 = v8 -> zget_l Rb l kS1 = v9 ->
  zget_l Rb l kA0 = v10 -> zget_l Rb l kA1 = v11 -> zget_l Rb l kA2 = v12 -> zget_l Rb l kA3 = v13 ->
  zget_l Rb l kA4 = v14 -> zget_l Rb l kA5 = v15 ->
  zget_l Rb l kS2 = v18 -> zget_l Rb l kS3 = v19 ->
  zget_l Rb l kS4 = v20 -> zget_l Rb l kS5 = v21 -> zget_l Rb l kS6 = v22 -> zget_l Rb l kS7 = v23 ->
  zget_l Rb l kS8 = v24 -> zget_l Rb l kS9 = v25 -> zget_l Rb l kS10 = v26 -> zget_l Rb l kS11 = v27 ->
  192 <= sp -> sp <= 140737488355328 ->   (* [comment removed for export] *)
  mem_wr R_segs M (sp - 192) 192 ->
  (forall R' M',
     zget_l R' [] kSP = sp + -192 -> zget_l R' [] kGP = v4 -> zget_l R' [] kTP = v5 ->
     zget_l R' [] kA0 = v10 -> zget_l R' [] kA1 = v11 -> zget_l R' [] kA2 = v12 -> zget_l R' [] kA3 = v13 ->
     zget_l R' [] kA4 = v14 -> zget_l R' [] kA5 = v15 ->
     mpost R_segs M M' (sp + -192) sp 0 0 ->
     mem_wr R_segs M' (sp - 192) 192 ->
     mem_u64 R_segs M' (sp + -8) v1 -> mem_u64 R_segs M' (sp + -16) v8 -> mem_u64 R_segs M' (sp + -24) v9 ->
     mem_u64 R_segs M' (sp + -32) v18 -> mem_u64 R_segs M' (sp + -40) v19 -> mem_u64 R_segs M' (sp + -48) v20 ->
     mem_u64 R_segs M' (sp + -56) v21 -> mem_u64 R_segs M' (sp + -64) v22 -> mem_u64 R_segs M' (sp + -72) v23 ->
     mem_u64 R_segs M' (sp + -80) v24 -> mem_u64 R_segs M' (sp + -88) v25 -> mem_u64 R_segs M' (sp + -96) v26 ->
     mem_u64 R_segs M' (sp + -104) v27 ->
     mem_arr 2 R_segs M' (sp + -136) 16 (fun _ => 0) ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x48)) (zupd R' []) M' MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs AddrP.f_inflate_table (zupd Rb l) M MD) T.
Proof using.
  intros Rb l M MD T sp v1 v4 v5 v8 v9 v10 v11 v12 v13 v14 v15 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
         Hh LSP LRA LGP LTP L8 L9 L10 L11 L12 L13 L14 L15 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 Hsp Hsp2 Wf K.
  zkeys. idtac.
  pose proof (mpost_stable R_segs M (sp + -192) sp 0 0 ltac:(lia) ltac:(rewrite two64_eq; lia) ltac:(lia) ltac:(rewrite two64_eq; lia)) as HST.
  assert (HAG : framed (fun X => mpost R_segs M X (sp + -192) sp 0 0) M) by (apply mpost_refl).
  zrebase.
  zstep Rfd.                                   (* [comment removed for export] *)
  do 13 (zstep Rfd).                           (* [comment removed for export] *)
  do 4 (zstep Rfd).                            (* [comment removed for export] *)
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?R ?Mx _) _ => eapply (K R Mx) end.
  all: try zreg.
  all: try assumption.
  apply mem_arr2_zero16; [lia | rewrite two64_eq; lia | assumption | | | ].
  all: match goal with |- mem_u64 _ _ ?a 0 => zfold; assumption end.
Qed.
End Prologue.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition pregs (p lens_ofs codes pb sp vgp vtp tyv : Z) (R : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l R l kSP = sp + -192 /\ zget_l R l kGP = vgp /\ zget_l R l kTP = vtp /\
  zget_l R l kA0 = tyv /\ zget_l R l kA1 = p + 168 + 2 * lens_ofs /\ zget_l R l kA2 = codes /\
  zget_l R l kA3 = p + 160 /\ zget_l R l kA4 = pb /\ zget_l R l kA5 = p + 808.

End FXG.
Ltac open_pregs H := unfold pregs in H;
  let a := fresh "LSP" in let b := fresh "LGP" in let c := fresh "LTP" in let d := fresh "LA0" in
  let e := fresh "LA1" in let f := fresh "LA2" in let g := fresh "LA3" in let h := fresh "LA4" in
  let i := fresh "LA5" in destruct H as (a & b & c & d & e & f & g & h & i).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac clear_regs := repeat match goal with H : zget _ _ = _ |- _ => clear H | H : zget_l _ _ _ = _ |- _ => clear H end.
Ltac close_pregs := unfold pregs; split_conj; zreg.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section S7IT.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.

#[local] Abbreviation PR := (pregs p lens_ofs codes pb sp vgp vtp (cty ty)).
#[local] Abbreviation cnt i := (arr_get (cntK lf lens_ofs i)).
#[local] Abbreviation cA := (arr_get (cntA lf lens_ofs codes)).
#[local] Abbreviation mx := (mxA lf lens_ofs codes).

(* [comment removed for export] *)

Lemma cA_range : forall j, 0 <= cA j <= codes.
Proof using C zc ret sp pb p wf cf bits nx ty. intros j. destruct C. rewrite cntA_eq. pose proof (cntK_le lf lens_ofs codes j ltac:(lia) ltac:(lia)). lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma count_loop_s : forall fuel i Rb l M MD T,
  (Z.to_nat (codes - i) <= fuel)%nat -> 0 <= i < codes ->
  m_halted MD = None -> PR Rb l ->
  zget_l Rb l kT0 = p + 168 + 2 * lens_ofs + 2 * i -> zget_l Rb l kA6 = p + 168 + 2 * lens_ofs + 2 * codes ->
  zget_l Rb l kA7 = sp + -136 ->
  mem_wr R_segs M (sp - 192) 192 ->
  mem_arr 2 R_segs M (p + 168) 320 lf ->
  mem_arr 2 R_segs M (sp + -136) 16 (cnt i) ->
  (forall R' M',
     PR R' [] -> zget_l R' [] kA7 = sp + -136 ->
     mpost R_segs M M' (sp + -136) (sp + -104) 0 0 ->
     mem_wr R_segs M' (sp - 192) 192 ->
     mem_arr 2 R_segs M' (p + 168) 320 lf ->
     mem_arr 2 R_segs M' (sp + -136) 16 (cnt codes) ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x80)) (zupd R' []) M' MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x60)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  ltac2:(KReplay.run1z (kr_t_P_It1 ()) [] "#+|Zp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000OQ!s-$10S11g001NS12Q11O1g002;S13g002[g003;S14Q11O2S15O1S16g003`S17g004`S18g005VS19g006WS1:g0071S1;g007QS1<p,5codesf5O2O1S1=f6O2g007nS1>g008IS1?g008eS1@!sB&9CS1Af6!sa'O2O2S1Bg009_S1Cg00:9S1Dg00:[S1Eg00;>S1Fg00;\S1GQ!s%1g00<AS1HO1O1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1O!ux$<ff3!s/$=]S1PQ1OO1O3S1Qg00>?S1Rp,1pp,8lens_ofs!tu'p,2pbp,2spp,3vg!s+$tpg00?HS1Sp,2tyO1f7f6O:S1TQ1CQ!wC$@QS1Uf8f7g00AUO3g00B]S1VQ!s%$p,1pg00C:S1W!uI/CXS1X!s4$!s+%!uU&YO1S1ZO1!s$'S1[O2S1\g00D=S1]Q!sl&!sU&^!u=-!w+%_Q1]Q1^f9O2S1`O2O3S1a!tz%Q1Uf9f8g00DZO3!tm$!sT&!wo1bO3S1c!sZ,:f9g00EbS1d!s]$!vA$g00FjS1e!wp-XQ!w_%fO1S1g!to%hO1S1iO2S1jO3S1kg00GHS1lg00HKS1mf9Q1<!sw$Q!v>-!s{1!ub&nO1S1oO1S1p!v:'qO1S1rO2S1sQ1rO4S1tg00IZS1uQ1^Q1mf:Q1\!t$7!w%+S1v!s,%wp,2lfO6S1xQ!se+;Q1j!se$!z'$yg00J^S1z!xg%L1S1{!s\$!wL-f>O3O2O6S1|Q!}J&Q17Q!z3RQ!z-,1g00M9S1}Q!}w%~O:S20!wd,2Q1~Q!w`%j!z;$MYS21Q1mf@f2!u5$!ww%Q!wr3nO1S22!u|&23O1S24O2S25Q1@Q1@O7Q1lQ1mf3Q!v|'26!v8,4!vw$!vS+27!sA,5!tD$yQ!vF$Q!vA5!z++!vG%28g00N\S29Q1mg00OaS2:p,2fxQ1m!y+=!s/+!s%+!s5%IO1S2;O1S2<O1S2=!|Z-2>!s3,!s$%g00PcS2?f7Q1~O2f6fCO6fBO3pB1000!s+Ai202M'pB1120i212R!s2%1S2@Q!uC$Q!u>A!u%$!tb%S2AO1S2BO1S2C!t~,DQ2?f?f>O2f=f<O6f;O3S2E!tkG!u1C21T!t|$2i232MD!s2$3i241M!s1$4i251l!s1$5i262Rb!s2$6i271i!s1$7S2Fi284fuelpB0128!x\$!{Y'6!{\$8Q19Q1:Q1=g00QeS2GO2Q1BQ1QQ1TQ1aQ1cQ1kQ1tQ1xQ1|Q2@g00RDQ2Eg00RcS2H!sd$;Q!#9~,@O2S2!xT$JQ!sv%?g00SJS2KQ1@Q2IO2Q1!sK$Lg00SgS2MQ10!tk$:g00TLS2N!sZ%TlS2OQ2JQ11Q!sc$f0O2i291x!uG$9S2PQ2I!y<$UNS2Q!sj$!sp%1!tc$1f0!sP%Q2NQ2Pg00V3S2RQ2IQ2Ig00V`S2S!t+$IO2O<Q2G!tp$!s9$1@O2O<f:O4Q!tw$W:S2T!}1$!ua,AO2S2UO2g00W\S2VQ1>Q1A!sj$UO2!~b&!um&UO2S2WQ2UO3O2!sO$?Q2U!t5$!sO'WQ1@!}'$2!s[&!t9-B!s=$11p-0!s%%!u]'1g00X6S2Xg00XVS2Yg00YBS2Zg00YnS2[!sI%ZWS2\!t4$GO2S2]Q!s?'[@S2^!s1&i!sx$e!#7y$2S2_Q!sZ$g00\JS2`Q2`Q2G!{a%aO2S2bO3S2c!sK%!sC+2S2dO3O3g00\iS2eO2Q1}Q2YO1O3Q13!s0$g00]US2f!t'%^3S2gQ11f2O2S2hf1Q!s5%3O2S2iO4S2jg00^QS2k!#A{&^oS2lg00_SS2m!s;'`>S2ng00`]S2oQ2og00a=S2pg00a]S2qQ!sQ&Q2nQ!sG$Q!sB$bAS2r!sB;eS2s!sB:cIS2t!u8%d4S2u!yL'S2vg00dWS2wg00e>S2x!sL%eaS2y!sL$G!w%+zQ!s9&HO2S2{O3S2|O4g00fDS2}O7Q!tM9Q!tH$!sb'X!su+~g00fdS30Q2|O4Q2}O7O7Q!uU9!t%B|g00gKS31Q2v!sq&g00h2S32!s]7f5O6S33!t>$1PQ2oO1Q2l!tFV~Q!tA/!srD!uQ9!tr:6O6S34!tOB{Q2wQ2z!tO&S35!tT-!s~:7O6S36O8O8O8g00hV!sL,pO2S37g00i8f0f2Q2Sg00ijS38g00jJS39!~_%!s6%jf0f2O2Q39O3dg00kV!yl%f1O3O4S3:i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__x2!s4$>i2?4__x3!s4$?i2@4__p!sP%@i2A4__p!sP%Ai2B4__p!sP%B!#414Q!#5Q-1<f1f0O2S3;!#51&f2Q3;!#5N,3;!|7$f!#5B$1?f3!#5^%>f6Q1Af!s@&f8!#;f712=!s+$>!s+$?!s+$@!s+$A!s+$Bf0g00l5S3<Q1?Q1@fD!tW+!}X$3S3=f1!#6Y'Df2f3f=O9i2C7__arith!v\$Ci2D2z0!s2$Di2E2H!s2%Ei2F6Hfuel!s6%FO2i2G1K!v=$Gi2H4Hcnt!s4$Hi2I5Hlens!s5$Ii2J2Wf!s2$Ji2K3LA7!s3$Ki2L3LA6!s3$Li2M3LT!#:Z$Mi2N2HP!s2$Ni2O2Hh!s2$Oi2P2Hi!s2$Pi2Q5H!#>$'Q!s+$!x&%!wz%4!s+$5!s+$!t2%7Q10Q2FQ!#>R>Q2`f7O1!#>QBp,1Cg00lRS3>p,2ty!#E#:p,2nxp,4bitsp,2cfp,2wf!#HG$!#H4,retQ1rp,2zcO>Q!szt!#D&4!#CN$Af@O2f?f>O6f=O3f!{E%>!yY&!{7$?Q1A!ys$m[S3@!z{%!sG&!tn$f1!vL%A!s4+!#GF9!s%/M!#Fs2O1S3AO1S3BO1S3CO2O2!{b-7!te&!t[,nfS3D!t[3c!t[0c!t[K!s%43B!tm5!t{3EO1!tsC102!tp3w!tp0!s4%Q!ue7!sV%!#SN,!s9$V!#Kx62Q3@!sF&@!s;-1?!s3'!uy32<!u?/FO2!u/1!#T#/3G!so$2lf!tL1f1O2O1S3H!t'$!#L]'!#Ru$3IO1S3JO1S3K!uO'i2R1s!uT$RQ1Cg011=S3L!{M$g012YO3!vF%!u'0XQ2;O1S3M!vR%>!#5#$!{`&Q1WQ!t8%NO3Q11Q!tz$Q3HQ3N!vm0R!v},Q1CQ!tD,45O3!tA3LO1!sS,?!s9$HO!tA'!vu&!tM%3K!w<,2nx!wi,2nxg015Q!#S4%O2Q3DO2Q2V!u5'2pb!#Y|%!t-$h!ya$3!sD:!w|%XQ1f!w|+2!#9M$!#[2$16nS3O!sU%yO2Q1@O3!#:4$p,1p!td,1pg017NO2S3P!#3n$!u#,zcQ1rO2p,2s!sX+g018!#Zy$MO1S3QO2S3R!s_,!#Xn>!s%=!|E$!s$>S3SO1S3T!uU'Q3O!t7&!uQ+2V!xT$Pg019k!t{%3R!ua%!v3-;:!#5W&!#V`$!zW$O2!s;%!z&'!vB$!s7$!}G%!sW%!#36T1GQ3S!uOA!s$%S3U!~p+!#Xz&rfqg01;XS3V!#]`+!u,$qO1O2S3W!t}&!sW1<`S3XO3!#Z?$!sH8=hS3Y!sH%t!sH9?0S3ZO3!#Zw+!sL8@8S3[O3Q1_!sE8A@S3\O3!#Y7+!sJ6BHS3]!uT&!{=&v!uS%^!sV8CPS3_O3!{r$!|#'!sD,DXS3`!st1!wP+!#Yi'o!wB22S3a!#Pv$!s$,!#;\:sfrO2fqfpO6foO3fj!tP,tfsQ!wo$!w]4uftQ!wX<!sC$!wS;!sC$!wN?!sG$!wI8!s@$!wD=!sE$]O3Q!w-4!s@$!w%7!s?$`O3Q!vM6!sg/vfu!ue=!sC$!ue;!sC$!ue?!sG$!ue8!s@$!ue=!sE$!ue8!s@$!ue7!s?$!ue7!y2;wfvO2fuftO6fs!#Ah$!sr'xfw!v1=yfx!v1=!sC$!v1?!sG$!v18!s@$!v1=!sE$!v18!s@$!v17!s?$!v18!se/zfy!uF=!sC$!uF?!sG$!uF8!s@$!uF=!sE$!uF8!s@$!uF7!s?$!uF5!xO;{fzO2fyfxO6fw!xO1|f{!uj=}f|!ujA!sG$!uj8!s@$!uj=!sE$!uj8!s@$!uj7!s?$!uj6!sc/~f}!u#A!sG$!u#8!s@$!u#=!sE$!u#8!s@$!u#7!s?$!u#3!wi:p+01@f~O2f}f|O6f{!wl0p+01A!sI$!uT@p+01B!sR$!uZ9!sF/!u`<!sK/!uf7!sF/!ul6!sE/!ur4!sm2C!sS$!tz=!sF'!tz@!sK'!tz;!sF'!tz:!sE'!tz1!wl>D!s\$O2!u_,O6p+01@!wx4E!sU$!uU=F!sK$!uUB!sK'!uU;!sF'!uU:!sE'!uU2!sk2G!sQ$!tXB!sK'!tX;!sF'!tX:!sE'!tX/!w,>H!sZ$!w,%!u;%!w,%D!w,4I!sU$!u3BJ!sP$!u3=!sF'!u3:!sE'!u30!si2K!sO$!t1=!sF'!t1:!sE'!t1,!v<>L!sX$!v<%!tj%!v<%H!v<4M!sU$!td=N!sK$!td<!sE'!td-!sg2O!sM$!sg<!sE'!sg'!uK>P!sV$!uK%!tF%!uK%L!uK4Q!sU$!tB<R!sJ$!tB,fap+01T!sG$1!#o'&!#o%&Q2fQ11Q2hf1g01E`S3bQ11O1O4S3cQ!#nh%!#i+Q!#hf@vQ31Q2{!#hf'dQ35O7S3e!#hl+eO8Q37Q3:!#gE$!#g9$!#g0$pB012=!s+$>!uH'!#X6'f1O!#Z<-f1O2S3fQ1Af!#qK$3gO2S3h!#eY4!#Xq+p+0!xi&O3!#dl$!#Rz&!#X~2!vs$O2O1Q3KO2fi!sD5UO2S3i!tt'1Q2XQ2YQ2Z!#tc$!#sv,`Q2aO1S3jO1S3kO2S3l!sJ'dQ2]O3S3mO3Q2eO2!sk93jO2S3n!s:'b!s[$O3S3oQ!#th0O!#tj'Q2j!xMD!x6>g01F>S3pQ!#n%%~O3!xF$!#sE$wO2S3q!#obI3d!#p+Y!y~G!#of+r!sVBzQ2wQ2~!sV+s!u0/!tO\!v@,zO3S3t!v2'!sa@3tQ2wQ!v_+O7!#qI$!{zG!s+$?S3u!z5,1?Q1V!#qG%1wO2Q3f!|1,3O2Q1Af3f4O2S3v!|L-Q1V!s='w!sK$Q3w!sf$!#_p,!#o6=S3x!|d1!#bJ/ffg!#5E$6!|s,!#hQ-Q3iO1S3y!tG&y!#e$%Q!~M0Q1yO!~5$zg01Fa!#jz3+01Xf1!#r@&!#5N2gQ11!#3$${!#5>Y3d!#vG:3O6O7S3|!#5%+d!x,H@S3}!t~'>Q3?!tn%~Q3f!w,4@S40f0Q!#G?$Y!#>9'2!s5%+01R!#4o&!#u9+!#3B2bQ3mO3S41!#3+1S42!vF+!#8TE!|eB!~u+3FO2S43!|p'44!#{\p4O6S45!#9D$46!t&,!#{lE!tm%CO2!}$'!||O@!#y:,?f!u]'7Q1>f3Q3gO2S48Q1Af2!t0$!|D@@f!#hq$@!x4$O2!|N/Y!|A%RO5!|A&6!}a-!$:b:+01XO3f!xB$9O2Q1?Q49!s<%2O2!#{C0!y313nQ41!#9k&!$-x3!#94F!|C<!wXC!#7^/4:!$&hg!z5+!z2[3Q!#8`d!#7;$eQ3AO1S4;O2!#AA/!zhM1W!si&<!zp,!#8rS!zz4!#6Y'?!#B$+?f3!{6$Q1>f5Q3vO2S4=!z6&4;!#94'Q!tX$!#8fG!{N5Z!{N1Z!{4@ZO3f3O3f1fhp+01SO7!{t%i2S1H!s1$Si2T2_H!uU$Ti2U1j!s1$U!{;$z!u2+Q!{v%AQ49!u4312Ug01GlQ1mp!#G`$jQ!$EF&!vH&!#5w,!#Gg$!#G]%f!#Gw'!#G}&2!sA'O4!s2/O4!#6U_!#?=%!x|'1!$EC-!s%7!$E7-!s$1S4>O2!#5X&QO2O3S4?!zV$y!t1$;O2S4@!|KK!u&E4@!u,'rO2S4A!#Df%{!t04!#B:N!sw%i!u4%B!#7kQ!xA&1?Q1VQ4>!u|$S4Cf1!#6-$1Vf2!t{$!s7+@!s:&iO2S4D!#7y<f0p,2zcp,2spfYfZO4!zj%g01I6S4E!#Gm$ITS4FQ1^!tF&G!tZ&25!$Cm$V1z!tu$!$5X$!#@S1!#@IE!#6jE!xj%TO2S4H!#6u'I!wPI!wJ224!wJ%JQ31g01J1S4KQ!zh,^O2S4LQ1NO3S4M!wn+!wlA!v/%f0!tq$!wX&!t8%Q4G!}m0=!w8$spfXO2!w1%Q3Ug01JTS4NO6!v]5!}D%!vb,!#JoE!$=$'!u&:!y8'@O2f!$5n$CQ!xY$Q!xI%3?!x='!t[e!va+!t[B4G!t[-3UQ4NO6O:g01KZQ17Q21!#5@%Uf0!#5B-O!$7;$4!s:05g01Lb!sW'!sA06g01MjS4O!s{0V!s{3i2W1X!t$$W!sj$O2!#XP%Xp+01WO2!$71'!vV%!#T>$Y!sH$Q2<O3!s;$CQ11!t$$O!$8&$VS4Pp+01Ng01NnS4Q!s{&!s^%O2Q2<O2S4Rg01P0S4S!sz2O6!#Y:%4R!sz$!tJ0Z!sS$Q1f!tJ2b!tJ,Tp+01PQ!tE+!sY%O2Q1fO2S4UQ!t@%!sp-!t@,U!sp$!t@0[!sS$Q1n!t@2!$^K,+01]O2O2!tR'p+01R!tO,!sh%O2Q1nO2S4V!tO&!t#-!tO,V!t#3\!t#%!ta0\!se$Q1K!ta13a!u{,Wf9!tO,!sV%O2Q1KO2S4X!tO&!sm-!tO,X!#^[$!t=/]!sS$Q3J!t=0!#^-%!t?'Yf;!t?,!sX%O2Q3JO2S4Z!t?&!so-!t?,Z!#^w&!tA/!vr%Q1G!$3K$4[!u`2^!tG,\f@!tG,!wR'Q4[O2S4]!tG&!su&4[!tG/]!#be$!tE/_!sS$Q22!u`2!#fK&!tB'^fE!tB,!s[%O2Q22O2S4_!tB&!sr-!tB,_!#g?,!tG/`!sX$Q1o!y{2_!tB,`fJ!tB,!sV%O2Q1oO2S4a!tB&!sm-!tB,a!#lb$!t=/a!sS$Q1XQ1YO1S4b!tE2!#r4+!tL'cfO!tL,!se%O2Q4bO2S4d!tL&!s|&4b!tL/d!#s&/!tS/b!sZ$Q1Y!w32!#xM$!tG'efT!tG,!sY%O2Q1YO2S4f!tG&!sp-!tG,f!#y?'!tC/c!sV$Q1I!tC4g!tC-gfY!tC,!sY%O2Q1IO2S4h!tC&!sp-!tC,h!$$,'!tC/d!sV$!$<r'!{11W!tE,if^!tE,!s[%O2!$SS,4j!tJ&!sw3!tO,j!sw$g01Q7!#iN,f<Q1~!u',!vM$g01R?S4kQ1FQ1LO1S4l!$>m,!#F84!s>/!s/$4b!#FG:!#FM&mg01RbS4ng01S>S4oQ4lQ4mO2dO3Q!tH&!z>$!$3-$nO1S4qQ4nQ4oQ4pQ4q!sP$S4rQ4kQ!sK&!sV$s!sK-s!sK&t!sx'oO1S4uQ1@!sK'uQ1@!sK&v!$hS,!#gL4fO2S4wg01Sag01U>g01V[p!#3F&X!xB'!#7G0fO!~U$x!xC+Q!#<V$@O2!sQ$\!sQ%!t<5gO2S4!#^u$4z!xs'!#@/&x!y:/!sE-1!#P/'!#_'2j!#@=H!#DT$!s+/!#I++[O2S4{O3S4|g01X8S4}!t[$L!#da$4~O3S50Q!s<,~O3O3S51Q30!#Jr&|!sE,!t,&z!sN$S52O3O3!#A\A!u\$!#Rz/!uh-!v{&!s%%f0!t~%53!$tn%1O2S54O2S55!s8&2O2S56O2S57Q1VQ!sP'Q1V!#nC$!#=I&!#Rv2f0!we$!$IE/1p!#`R&Q1V!we$@O2g01X[S58Q4xO1O6Q4Qf<!#={$59f9!}K+1VQ1D!u;%g01YaS5:Q1~!sO&;f0Q59i2X1en10112900021012X0!y\64w!yG$5<O3e!t,,38!t&%ZfS5=Q1@Q1U!~Q$Q1nO3n010!s#$200!sy'!sf1g01[FS5>!sZ%4tO3g01\IS5?Q4uQ4vO2S5!s\,3uQ!#gw2!vJ/fwfxp+01`!#gw&S5A!#^]+4!#i7%4!#i7&S5BeQ!s&&fzQ4wQ5AO!#hQ24wO1S5CO2S5DQ1AQ5C!#hT%S5EeQ!s&&g01]1S5F!$pP5XQ!$p3,5Gf<Q2XQ15g01^7S5HQ14!{u$IQ5CO4Q1!zm$I!#6-1Q4kQ!#5y5!s/2X!#666g!#5}>!td'J!#4]&lQ5JO2d!wK$^WS5KQ4t!s%$kQ4u!xr$!#5,'^!#5,$5Lg01_Cg01``g01b=p+01^!#3Q/!$se4VQ5G!uD$IO1S5MO2S5NQ2?f=!v:%Q!v5+1n!|}&^!#]y$!sD13I!wi&yO1S5O!v]+PO3!#ix$!#:f%6!vh$!#4v&g01cZ!$uA8XQ2BO1S5Q!v9,R!ww'!tc2!uR$!td%5IO3S5S!wzRG!s><3MO!wxBO1S5T!wz-T!wz'dcS5UQ4r!s%$!#:1$nO1S5V!tV$HO1!s[&!s7,!x4&Wg01eOg01flg01h!z?$^g01if!{98!v@/Xf<Q3Ig01k7S5YQ5C!t%,S5Z!#3B%!|O%[Q!vE6!#:w$]Q5CQ!#XP$!se-\O2!#6},!sp%OO2S5]f0!#:6/!#X`=!#:0>!#9E+{O3Q3!#9V&2{Q!#WW$4L!vb$!#@w$!#97H!t~2f0O2Q1]f0Q5\!#8A+f0Q5OO1!#7|%5Zg01kW!vY-!#WJg!#aM'!vk&^!#WZI!sX'!#V&&O3O6g01l@!xy+!xb$!}C4Q5[O4Q5SO3S5_!{tL!s28!}H/3O!{rBO1S5`!{t-`!#Ck$5KQ!#CD/fO1S5a!#CD+5a!{b&bQ4rg01mCg01n`g020!#4s/1jQ!#4s:XQ!#4k$c!#4k73I!#4k$5]!#4k8Q5]!s=5!#3c$!#Cn1g!#kM$!#3u%P!#A0$d!#5<A21!#5<9!vu%AO1S5eO1S5!$\-'S5g!xF81VQ1jQ5[O2S5hO4Q5_O3S5i!xQIG!xN1!x]/p!xBAj!xB-j!#I/'4pQ3N!x4,3N!x4&k!x\$v!%1EB+01fO3S5lO2Q5Cg022ag024>g025!#H>+W!xj&5h!~,+!#Yn%j!x=$S5m!#G=2!}g3c!#G:N4BQ!#F`$nQ30Q5n!#F%MS5o!tQ'!#E{+f0Q1iO2Q!#Ek$pQ5p!#EC0S5qf0Q5!$_&$!#dT'1V!ug$@O2Q58Q5hO1!#Dv6Q5:Q5iQ3IO2f0!#EN$3IO2S5r!#Ds:5h!#D`4Q!#D[,!st%!#D[01!sa85>!sU%4rO3Q5!sG+!$'c9!#j6D!$&z,!#jXcKO2S5s!#o#3!#{F[!#x6+y!#x-1!$+qG5t!v4&3~!$#w%!to$u!$1k+2O2!$#w$!$/g$!#n~9@S5vf0Q1AQ5OQ3CO2S5wQ5OfAfB!#o0&S5xQ1>Q!#GF'!$0_%5yeQ!s&&f?Q5CQ5x!#H+'4;!}Y&5lQ5CO3S5z!#Hk$5z!#w-%S5{eQ!s&+!#H$8!#4i-|!#C/5JQ5zO4Q5iO3S5}p!#G{S!#4v9!#C#H~!#4m,~!#:1'5kQ5k!#Gv&!#Br/!s7,!#5$$60g0278g028Ug02:2p!#Br$2;O!#F<:5eO1S6!tR,62!v381VQ5z!t;,O4Q5}O3S63!#7xK!v45!#FY94[O1S64!vH?!s$,S65!vR,65!#8A%r!vO$vQ5hg02<Qg02=ng02?K!v-$Q63Q16!#7U&mQ!#7U3!%Ij%!#Yk7hO2O1S66!z-$67!#7y'!%:S$5m!#R_$5m!#5j+m!#5j<!w-8!#9~>gO3S68Q5OO3S69!#C0,6:!#>V5JQ69!#?+8mO4Q5dO3O3O3S6;!#7@,=!s2$!#7=;m!#7=>=f0!#7<4!s`95>!sT$!#7;,mO3ei2Y2zLpB212Yg02@h!#rh%c!%H1$Q5hQ2ap+01Y!$9Q1g02B7S6<Q2]!$9\,]Q2b!$3O%O2S6=!$3T5!$K1[3rQ45!$#\K!#R3${Q4AO3S6>Q31!#=H+!$8?Y>Q3f!#76$?Q1<f!$%M$!#=a%!$$a$Q56!$,t1!$8@25w!#=g&fA!$#J+2BcS6?!$$e%5hQ2N!$JD$6@O2S6A!t2$s!$&d$6BO2S6C!sR,1^O2S6DQ6BO2Q2M!t{'?Q!%D:,1!#^d%g02CNQ1?!%4]$O1i2Z1y!sJ$Z!sP&6AQ6Dg02Cl!so'!s%/V!s{0!s19!#BJ&!}U$g02DR!tJ+E5!#_A$0O2O4O2i2[1m!s]$[i2\1n!s1$\Q5h!uy$!~<%hO2Q6@Q1^Q2Q!%Fh,1!vA$N!tR;0!se&2Nf0O1O!%2v$9Q2a!so$!%Fk$^O2O<OBQ6!s%$!s;%6B!%G;$!%IZ4!#Ei$2S6EO1S6FQ2`!#4I$!$,>%!%F;$6E!x~%2N!sC&!#7e,2S6GQ!%In,!u4$?Q2OQ6FQ2PQ6EO1Q!%IGDQ2RQ6EQ6E!u$'E!u$%!t]'!wm%f0!#4W-!$5v$9S6I!th,!t;&0!t;,2`!vr&6Ig02EYS6J!sR$!uD-!vs'!uq+O<O<p+01`O4Q6Gg02F=S6Kp+01iO!zB%@!sU&i!vH$!%Jm2!#8,%S6L!%&@%!%<@&!s7$!#4i$!vy&LO2S6MQ6L!$Z8'?Q6LQ!%Jk,6MQ!%Jk;!tQ%!$Jt$!$;M0!$AC&!#4x43n!#4x'!$AK6!$8I-gQ11f4O2S6N!$8G-S6Of1Q2iO4S6P!$H%e!#F7'S6Q!$@jZ!%D9B~Q2w!%H3&IO2S6R!tB+SO7S6T!$32N5nQ4LO3S6U!$7j+6>Q4A!#ZE'!$@VPi2]4__x!%=r$]!s+$!$@d11Q5uQ4=!#5u%1VQ4D!#[%%3O2S6V!#TP%S6W!sF$<!$8>%!s'$!$I#A!$@]$]!#7q'1!$@c&k!$@c0k!#@V9k!#@V$X!#8L$Fp+01d!$@a+^3z1!s3%^i2_3H!s3&_i2`4cstr!s4$`!s+$FO4Q6CeO9Q!%Gk%2F!$1[&cg02GbS6YQ5!}g$aO4Q39O3S6ZeQ!s&+3Q16g02HcQ1m!#Wc%d!#TA/68O2S6[Q5mQ5OQ6:p+01XQ5oQ5qf0Q66!#QH05tQ!#KD&66Q3CO2Q66fBfC!#;#&O<!%_q'g02IkS6\!tB%6YQ5mO1S6]g02JnS6^Q1;Q1^O1Q6:!%5l$jQ1yg02KkQ6[!t[%!#^$$2Lm!u4,e!#w\-67Q6^Q2a!#C`BhO3Q66O3!#7K0_p+01Z!%Id21!$MJ2g02N7S6`!s1&`!sK$!yo$a!$`{0`Q3kO1S6bO1S6cO1S6dO2S6eO3S6fQ3o!$`z?6bO2S6g!sM,S6h!#4^&h!sY3!t[$Q!tN+6cO2S6iO3!sE'g!$a`%!so&j!sf4f!$Ou&l!$O~+!$b;%6k!tv16j!$bF-!s$'!#5s7!$GT&2!s6&6Nf4!$GB-!#5x%!#DC\34!$F'D!#6-D!$A;-!#7GU!$Gn-1ZO2S6l!#66'm!$Gqe6lQ!$Gf3S6n!t$f2~!$Jz0!#P%-!s%-!%k^&!#Os2oO2S6p!th%!uj+!#ZN`v!$et/!$T5C!$f-[!#J-'S6q!sVA5n!$\%,UO2S6r!#[2'!tOX!#;W$!sl+S6s!uUu!xM+4{O3S6!$h]H6tQ2wQ!uUc!zr&t!$'q,q!#3N$u!un0Q!%c$8Q36!ttBu!#O60!s$,8!s$/!$XoQ!#?7&B012A!#8P5!#Og$4O2Q1?f2!#`9$6v!s3&!$Kv%4Cf6!#P0%Vf7!$PZ$4!s7-6oO2f8O2!#Ff$!s0%>!$`k,V!s^&iO2!#@F%8!#:6$!$%M%6wQ!%Dt,?Q1VQ6wQ1^O2!s>$!ss2f9!$/&$6x!sd&x!sd5x!$-s&wO2S6yO2S6z!sr%2Vf<Q1?Q6zQ6wO!%3M'!$[B9!s+;!#A{=!s+$A!#B%%!#p^$!#[Q@i!#Ay${!v1%|!un%1\!uS&{!$eK$!$T6$1pQ6{!#BI$CfDfifjfkflfmO=!#S{'OIQ67Q2Ng02PKQ1EQ1FQ1J!#5,$}Q6_O2O1Q1\Q6yO4eO:!#@R'Q!#@M$eQ6YQ67O1Q6_O3!%ys/g02Pk!#Bq%fQ6|!#?wHiO3Q6{!#?w2~!#UQ$p+01\!%{H&!tP&f!tP$|O1Q6~O!%{['fBp+01g!vmFj!vm$70!t7$71!ttIjO3Q70!tt272f!|@4!#Mn:6g!#Mn+!#N:;l!#N:5!#?GI2if3!#?G1!#NP+73!#?O]3O7S74!#?Rd!#>PD!#=p-q!#8fk4B!#65/!#:AF4J!#8X+34!#6_+!$hJS!#6S8>Q3ff3O2S75Q6v!#6?%!#6-+5!#6?$3!#Ut+!s=$4!$_v$76Q1VQ76!#6#%5O2S77O2S78!sg'Q78!#3&%Vf4!$]G$2!#6~$!#4_Q!#4Y,!#7Q-!|m&Q6X!{l%9!tG,9!tG&!%db%AQ6X!#4M+Q!#Ol&EfFflfmO9!#M?%5Q!$YH1hf!$ZE8!~_%gQ6YQ71O1Q72O3O2g02R4!s`'!tR$!~&AkO3Q6X!~&/S7:!$s0>!#K&'3nO3S7;!$s>?!|zE!|[F!|9O6q!$p#e75!zE&3!zE+4!zE%!#fy&!#==&3!#==-4O2S7!$p$UA!#7B9l!#7B$=!yK-7=!#V9%fmfn!#V8&!wnB2bO3S7>Q!%2s+!#kXV!#MUO6s!$kTQ5u!#{B%!#Az%6WQ3U!$k1>!v$+Gfl!#Vb'6g02S?!#;c+h!|&$9O!#:u&7!#VO$79Q7:O!|O'iQ6Y!~$07=O2O2O!#;RIlO3Q7=!#;R0O3Q1OQ1DQ6}O1!u4%g02TC!&9A%0!#Y_&!sw8mO3S7!%98:m!y%%@!td,7?Q7@!}u1Af5!$5%&!#QC$!$Ff/!sz4n!sz%B!#4R$7Bf0!{%%012V!#Zw-7B!#Zw$7BfHfI!#nx,UV!tW%O2g02Vi!uK:O6!#Av,!uz,!&?]$2X5S7C!uF+Q7AO4O2O6Q4Eg02YHS7DQ!sF%!vS9nO3S7EQ7B!v7-EQ7B!w^04Q7D!tP,2!tP/!uj$6i2a1a!uo$af0!t86Q1V!t;$!sz-3S7Fg02ZW!td8Q3}Q!%1-,o!%1-0o!zb$O!%1-3!%0]O!%/}D!%/CV1W!#UV5!s%53J!#U\'7G!#Uq57H!%02c47Q!%/v&7HO!%/vMo!#ei0of}!w5%!%/v&5O!&D#,1!#d&/7FO2O6g02[d!xa&o!|n/I!x5,g02\DS7J!#n>%!sA-3S7Kg02\dS7LQ7KO1O2Q!sN+!s{$2!#qX,!s]/MQ7LQ7MO1!&BN>XQ!$+m,7NQ2?fG!$$hS21O3!~s92!%x+$7OO3S7P!|R0!t357PO!$$~6!#6R/OO2S7Q!$AV97QO!$AVG2!%,}%!$P39Q7!$P%&!s$-2f4!#4/$6!#7T%f0!wK01!wK9Rg02]=S7S!wB%5=Q1mQ7NfH!w'U2!w'<2!w'%TO3S7U!w'CU!w'ETO2S7V!v;;V!w'J2!w'BT!w'4S7Wf5p+01n!w1$!$3U?!s8+!$7/7!$3y9!#3c$S7X!#3j4!s$?S7Y!$3n+7Y!$6m$7Zg02^ES7[!$X?&pQ1y!$E?+1y!sN&\!$S`%2!wk$]!}30!tX,S7!$X{&7]Q7!$X{%7_g02_7S7`g02`TS7ag02b1S7bp+01jQ7W!$4z+1b!s+$!#q}%cNS7cg02clS7dQ3O!wf64!wf+S7e!#ZE$3Of0!#Zu%O1S7fQ5=!$fk1!sm53!sm-g!tQ+Q7cQ7df0!tI$b!#cp$7!$6=$7i!s}6b!s`2Q7e!$,-$S7j!sU/38Q1>!sO+f0O1!sD$!s8%f1!#tP$7k!#8#$!s<&0!s<$!s[,1!s[&!sK%S7lQ7k!sD,2!sD0g02dIf0O1f0n20!$51&12!s-%0i2b1b!ti$b!se$!&O{$bf0!u9%Q1bO2S7m!uS$1!u0-d!&=<%7n!tj+11f2f1O3S7o!u4,11!sO$3S7p!sa,2f1O2S7q!sa$!u;'rQ7o!sI,3f2O2S7s!sI-g02dk!tE%!uB9!u=$[!s+$\!u#&7r!uF$[!s+$\!$;i%!xm15!xm-t!x6'!#ZV1=!#Z;;2c!#Z;@!$$za!#i-'5^O3S7uQ30Q!$#l+7v!#@_H!$#g%1!$#g$7w!$mX+!$mw-6RO!$[9+S7x!#gZT!vY0!#9R&f2!#>q-yf3O3S7zQ!$Nz,!s%%f!$oz$Q56O2S7{Q!$$-'Q1VQ7{Q7<!$\<%!#dy=!$jG/26!#9\-,1pf4!#A&'!#EA$E!#}M%EQ7hg02eKS7|Q1b!#ib3!#Pd@!#{$&6dO1S7}O2S7~O3S80!#y927>!sb4dO3!#yM%O3S81!#{G96e!s/'i!#z_,!sz%;!sf+O3S82!%]N=!$0s-!$0y,5O2S83!#y~-!%BZ/!sY76O2f6!sJ-!#bA/S8!%C%f6R!{Y$Q30!%\J,85!#vK_4@Q31Q!%=B+86!#y%f!#Ph$JO2S87!#z6'!%D$'S88!t3g{Q!#yN&87!t$+9!t$`!#yQ%!#|/'8:!su`52Q31!%_b+S8;!suC3r!t?D!#x>[!#5z+8<!%XF:8O6S8=!%c4g51O!#gmF51!#yG1S8>!#wL0!#6rTi2c4__x!&N[$ci2d4__x!&Nc$d!s+$@!#4}8!#7E'!#Y$-8?f2O3S8@Q1?f6!%FZ$8A!#a0%6!#a0$7O2S8B!s:&3!#wk$!s:$C!#wn%4O2S8D!s['f7O!%dm$S8E!#QJ$!sT%F!#Z+'f:O2S8Gf=O2!#xK1Q1Vf8!#8d$1`!#b<':O2O2S8H!#ZE$8H!#Cv%S8I!#bL7!s+A!#w8<c!s+$d!#SV+Ap+024!#RQ+S8J!&P-%2zc!sB0!#9n22ftfv!$}A&Ep!%z:&mO?!#:,%2O6Q3OQ7g!#E>$8KQ7|Q7g!#:#A81!#8|780Q82!#ch3!#8X,!#7GD!#??-!sH9!#6:D!#5OD!#4oD!#4Ba!%/:'6R!#6;$!#4M,L!#4M~!#4MB!#:q,MQ!#42i7w!#42G7w!#423N!#42b!#4&$!#3zD7zQ8AQ8BQ8CQ!#3$,8!#3$'OQ!~v/9O2S8P!~v48H!#H|$8Q!~`&Q!~`+R!~`~0Q!~N0!#E>,4!~NX!#P:-8KQ!#Pj%8SQ5=O3eQ4QfI!%Ls$8TfG!sV23O!$_o_23!#Z$;3!tT%UO3S8V!#Z$A8!#Y?5!#Z$18UO2S8W!#Y898W!s~6nQ7g!sT9U!#Yf48XQ1n!$a3&I!s2$!$a34S8Y!#Ut&!vU08X!w#$f0Q8T!s\7Z!#VH+8[!w]&!#WE&fVS8\Q7[!$a{2If0!%7n6!sL7f!sL3O3S8]!t6/Q!t1%5>!sW$4tO3!s2'7\!uu%^!sU%!ym$Y!#YD$p+01cQ2?fIQ8XO2S8_f6g02gYS8`!#>4&UQ8_Q1~!&N>+S8a!#U3%!sE0!&HQ,S8b!sH7!&CJ,S8c!sH7!&>x1S8d!sL7!&:L&S8e!sE7!&6d/S8f!sJ7!&3r&S8g!sE7!&1l+S8h!sD4!&1k&S8iO2S8jO2S8kO2S8lO2S8mO2S8nO2S8oO2!%JL'!w$$Q1!%IN&S8pQ4i!sD&3WQ4i!$['%3WO2!z^&!%J<'8qf=!$jv+!zS2!sL'f0Q8q!$iC53W!$h\+8p!s5&4Q!uB$!t0,rQ4S!tq2!t@81~!t@1!$zt41!t1&8aeQ8`Q8bQ8o!u|3IO3S8sQ4g!s?%!yM%Q4g!uz%!y\&!u}'IO2S8tf>!ux<!$l?$8t!us5!zN'!uv+s!s8,!uy&!t+$u!ut,I!uo>!t7&u!uj5!s},8b!um%cQ8n!um3YO3S8vQ4e!um,tpQ4e!um,t!um,YO2S8wf?!um<Y!t\%w!um9t!um/v!s8,!um&!t+$x!um,Y!um>!t7&x!um9!s}%8c!um%dQ8m!um24!|T$yQ4c!s?'!~?'Q4c!$g;&!~R+!uu&4bO2S8zf@!uu;4b!td%z!$qv6!#3H+!uy+y!s<1!u}%!t4%{!u}+!%X//!u}2!t?'{!{X6!t%08d!v%%eQ8l!xp3oO3S8|Q4`!s?'_Q4`!uz'_!xj+oO2S8}fA!xj<o!tZ%}!us7_!ul-|!s5&!xd&!s~$~!xd,o!xd>!t1&~!ue7!sz$8e!u^%fQ8k!u^222O3S90Q4!%84%!#75&Q4!$lt%!#M/+!uh%22O2S91fB!uh;22!t]$91!{T7!#8:&!um'9!s:0!ur%!t0%2!ur+!%`L/!ur2!t;'2!{X7!t#,8f!uw%gQ8j!{Z3[O3S93Q4\!#81&^Q4\!#81&^!{L+[O2S94fC!{L<[!tX%4!#8#6^!uh-!#:l$!{>+!s~$5!{>,[!{>>!t1&5!#7p6!sz$8g!u^%hQ8i!u^23JO3S96Q4Y!xW'2pbQ4Y!xT'2pb!ub'3JO2S97fD!ub;3J!tW%7!xQ72pb!ud-6!s7+!uf%!t&%8!uf+!%hV/!uf2!t5'8!xK7!s|&8he!}p3KO3S99Q4!%:Z&3aQ4W!x?'a!}p+KO2S9:fE!}p<K!tL%:!x?7a!uY-9!s5&!}p&!s~$;!}p,K!}p>!t1&;!x?7!sz$8ieO4!s$1!'Jt\!#AK$O:eS9<!~e3<O3S9=Q4P!s?'jQ4P!#5E&j!~[+<O2S9>fH!~[<<!uH%>!#5E6j!vS-=!s5&!~Q&!s~$?!~Q,<!~Q>!t1&?!#5E6!t1-!#D3'!%uz$jO3S9@eQ9@eS9Af8!$Dn'20f6!$Dn0S9BeQ!s&2f9!'M/%6!'M/'9CeQ!s&2f!$7h,6!'MB09DeQ!s&2g02h!#M3$Vp+02!#`@-9!wK%!sr'7Q!%CT@f0O3!$7G$e!xy&B012ef!#]Q'f1O6O8!%I377N!%I3$9FQ8_f6!$2y$!s,$nO3e!sY59FQ2?fIf0O2S9G!sW3S9HeQ9H!#L%&!sd:HQ7WO2S9I!$&5%!se%mO3eODi2f4Hen!#Vp$ff0O1Q7LQ7RO1Q!$-+&39!$-+'!$&x17ZQ!$%-$7\Q7_Q7`Q7aQ!$#|AQ7f!#z,%!#~7,!#~q/i!sF5!sf0j!sF/!#~H5!#}}+f!#}Z$S9J!#WO$!s<&0!#~k,!#~H&!#|3,9KQ9JQ!#~H/!#|-/hP!#~H<!td$bQ38Q9KpB!#~C&m!|a&!tx,n!tQ%7LQ7oO1S9L!to&7LQ7pO!ua+q!$$0-9MQ9L!s@'s!$$+0i1!#}jC!%/w&!tY%9!'Q:$Z!s+$9f0Q7t!#w[5!#dC17>Q2^!s>$_!$qq-!$I85!#}HCg02iRS9N!#dh9O6S9O!#aqB!$~9,!so;xO6!#_r[!#_f37zQ3<!wS'PQ4=!#5R&!#|n,2!#k0$6VO2S9QQ7<!#|n,9QQ77O2O3!sm+!#_+K!$?2-26!$?2/!#}85!#3'$7!#}=;Q7|!$'&2!x^8!#}547}!$E>%9R!#|36!y<+!#||&9S!#||97~!#},<!$U%'l!#}o,O3S9T!#kU^!y9:85O6!#kn~!#knn!#x]}8<!#ih@6R!$uZ/!#k3,!#v|d!s+$!#ip%Q!zS58@!|>+!#ip/8E!#i_%8GQ1Af:f9O2O2Q!#tpx!&=3%!#tU]>!#i,,!#tJ&Q!}9>9S!|G89RQ9T!#tG`!#6XD!{W~!{WQ!#sg|8MQ6S!{,/N!{,~!x#$P!z|1!#q]&8PQ1Af9!#}$$Q!#q4x!z|0!#q'W>!#q'38SQ39O3eQ!#pi/8[!s<&!s5&]!s51^!s5%!#k1124Q9E!#J^$!#F`%p+01nQ6?!%F53Q9EO2S9UO1S9V!$>x%Q!%F-'9UO2S9W!%C%$25O1!%J`%!#=^$!%Ey,9VQ9W!%EtI9UQ9U!#N[%9UO2O<!t'$!t3,!%Du-!tC%S9X!%HD;23O2S9YO1S9Z!%Fe$!tw&!u<,YO!%HD+!t/$!#sI+2S9[!uI:ZQ2PQ9YO!%HDJ9YQ9!#W7%!tA$!%HD&!t@$!%H%&!tj$!%H%>Q6J!v,39X!%Gm&mO4Q9[Q6Kp+026!%Gh026O!%Gh6!#N]%5!uj1\!%Gu1!s7$!#B\$!vR&\O2S9]Q9\!%Gu,9\!%Gu-9]!%Gu<!tD&6!tD/O2!t,$!%IX427O2S9^!ta3^!ta3^O2S9_Q9^!ta/^!ta0_!%IX?28!tT&!'`='!%+36!&j94!#Hr&6gO3Q!%;0+!%Ij:!%IK$!$zY/3!s625Q83!#X_%!$?=B!$xlO!%/~B!$=o$!#]]$`Q30!%XU%6R!&5x$9a!#?v+!$'{V9aQ!&Ru/8=!'irG!uYQ!$;?89O!uqC{!uf07uO3S9b!ufbb!uf1!tj::O6O!'lrb9`!%7Y,zQ5^O!&i;J!#@,D!w0Q;O6!#>%04:!#={g!%#%&B012Bi2g4__p!%O/$gi2h4__p!$>N$h!}tCV!&ho$!~q$f4Q1<!$T#%9c!#3?-cQ1@O2f6!#33$!sZ$8!sZ&1Q1<f4Q8?O2S9d!s[/d!s[%!#G@$1?f6!sK$!#Qn'f!#6e,f6!#QO,Q1>f=Q1A!$>y$!sb%5f6!%6$E!#?rB!'lT/!s+$g!s+$h!#R@-:!tr'!'ml$!'[G%!#7V4:!#7V13=!sP4!su&O2!'mD+!s`%!#9{$<O1f3f2f4f6f8p+023!$2~&i2i3z18!s3$ii2j3H!s3&j!s+$^!s+$_!s+$!%Q|+!xC&!%}+=!{Z:N!|pU!$K\'5^O3S9eQ30!&t%+!#R3D3!'3z+!$;6\9e!$;6G9e!'w6/!&iUT!zn$6Hf1!zb/3hQ!$:1'7!'&L%7y!'s~$!zT;!$WC04f2!#@5%!xb%p+01kQ!#kv3!#eA$f!tX+f!&]c/!zJ&4!zJ1O!&KFk!$[q:7uO3!&J=h57!#]:'!&J%&!vo$!&Ic=!#JY3O!&Ic'!s|$8Y!vA09E!#CN$g!#nS,fQ!s5%!#r$%nO2S9h!#r$+n!#nS7;f0Q9h!#nK5!t%/!#nK'1nO3!s@$S9ieQ9i!#tl3fO3S9jQ4T!#h7+4T!#q?&bO2!#LK,11Q8ZQ1!#vm-j!s5&!u8&fO2S9k!u8,f!#t:=!$;9$9k!#pe6b!u@7fO3!s@$S9leQ!s&$Af9f:f4!+@Q-!+?[3!#qD'!#q7$f:!%#O$!+?#,26Q27Q28!{a$f7f6f5f4g02j6!#qg%8f>!#qi0f@f3O:f2f1f0O8pB!#h0%!s+A12!s+%1OA!#o~:1eQ64!#MT$m!#p'ImQ!#oz4e!#q-;?Q7]Q4k!$p%$Q4n!#HG%!si6!{1$Y!soA7_!sd%!#pd8k5Hmore!uj$kf0O1n200112R01021112X1112\!t7$R!s+$!&~?$Hi2l2M!&@Q$l!s+$Si2m3HAG!s3$m!s+$J!s+$I!sW%!tt862!#sm%n!&=z$6;O2Q!%c'']!%2k&!zS-6;Q1!#~@$4Qf=!s2$!#yL4!~o$!&=M/!w\7!tB%!#ta$o!tD5!%~051J!$Be3!t8J!t/7!%~W%5k!xO$!sm3!xJ%OD!&AR8|!vV&pQ2?!&-D:!vU/5}!vU-<!vU:!$I9/5}!&A8&!&dU%!th$a!uW9!tU&38Q16Q5=Q5}!ta5g02k?S9qQ5KQ!&:C4}!v{5!#VN+3!t^&!sE-101!tlRg02lAS9rQ5kQ!tT%!&;6$}!wH$Q!&Xa$6!x@$!us>OB!wW9g!wW&s!v$%5}!tlLs!vZ3iQ5}!u`Z!sr&!u[%5zQ5i!u><I!xx%!$&C$tf;O6!sv5!&HI$!&F3:!yu/_!$&`'!$Be5!sQ3!&0Q%!&@a6!z9%_!z9M!tq'!v],_!t}6!z4;!u,$!z43!sM7!&Ax4!zS%_!zS[!u-'9rQ4r!zN0_Q5b!$N{$!s3$4rO3O3!v2>OBO=!zR9R!zR&u!x4;5Y!wa1S!wa?Q3O!}G'!'43$2!&QF%!z\Lu!wq3S!wq:U!wJ6S!&FD7!#3#-S!#3#[u!wR3U!wE&S!wE$g02mAQ5VQ5W!~|%S!~|>!&gG%!x_5N!#7Q8n!|Z4I!$WM&59!|Z7!&^U+!z&LN!w?3I!tU6!|2;I!&h:7!#Xv$5!{}5!tbR9rQ4t!{f0I!$Wc%?Q4uQ5L!w8%I!#76Q2D!{b&v!#76%I!x{Lv!vK21~Q5I!#>42!srQ!yo%5C!$]$$!#769i2n3LSPpB212ni2o3LG!s3%oi2p3LT!s3%pi2q3LA!#BX$qi2r3LA!&^$$ri2s3LA!$%u$si2t3LA!#L[$ti2u3LA!#PK$ui2v3LA!%$k$v!s+$M!s+$!&?3$Ki2w1!#Cp$w!s+$mi2x3HST!s3$xi2y4HCr!t@%yi2z4Hl1!&l}$zi2{4Hl1!t$%{!v+5!'dt'Sp+01R!u~%!'dV$!u~%OO3!#E`$v!s+$u!$2J$!$2H/!s/&!sF$S!s+$t!sLHs!sL+1!sL>r!sLHq!sLHp!sLHo!sLHn!sL=i2|5Hret!%PI$|i2}4Hre!+IH$}i2~5Hpro!&=C$~i305HspalpB0130i314Hs!+MO$31i325Hz!sR&32i333Hsp!s3$3i346Hpcei!s`%4i353Hp!tp$35i364H!s{'6i373Hpb!s3$7i385Hro!sz&8i393Hnx!s3$9i3:6Hbits!tN%:i3;5!s6$!s5$;i3<4HtyD!s4$<i3=4HtyC!s4$=i3>7Hlens15!s7$>i3?7Hcode!ss&?i3@6H!$@B'3@i3A5Hof!sE&Ai3B4Hof!sC%Bi3C3Hwf!s3$Ci3D3Hc!s3%Di3E3Hl!s3%EfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8!#QM&f3!#Q+%Ii3F4C_lfi3G4C_cfi3H4C_wfi3I5C_ofsi3J6!s/$2i3K7C_!u&$i3L8!s1&2i3M8C_!uc%i3N5C_tyCi3O!s/$Di3P6C_bitsi3Q7!s0%2i3R4C_nxi3S6C_roomi3T4C_pbi3U5C_pali3V4C_p0i3W7C_!xH$i3X4C_spi3Y6C_zromi3Z5C_sp2i3[6C_s!s^$\6C_p!sC$]5C_reti3^6!s/$2n>0!s#0!zi'I113F13G13H13I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^i3_2C'pB213_pB012G!s+$!&Aa$I!s+$J!s+$!+RA$L!s+$M!s+$N!s+$O!s+$!+Q[$!+Q4Gi3`2I!t-$3`!s8$8f0O!sN%8o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma count_phase_s : forall Rb l M MD T,
  0 < codes -> m_halted MD = None -> PR Rb l ->
  mem_wr R_segs M (sp - 192) 192 ->
  mem_arr 2 R_segs M (p + 168) 320 lf ->
  mem_arr 2 R_segs M (sp + -136) 16 (fun _ => 0) ->
  (forall R' M',
     PR R' [] -> zget_l R' [] kA7 = sp + -136 ->
     mpost R_segs M M' (sp + -136) (sp + -104) 0 0 ->
     mem_wr R_segs M' (sp - 192) 192 ->
     mem_arr 2 R_segs M' (p + 168) 320 lf ->
     mem_arr 2 R_segs M' (sp + -136) 16 cA ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x80)) (zupd R' []) M' MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x48)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T Hc0 Hh HP Wf Hlens Hcnt K.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (Hcnt0 : mem_arr 2 R_segs M (sp + -136) 16 (cnt 0)).
  { eapply mem_arr_ext; [exact Hcnt|]. intros j Hj. cbn beta. unfold cntK. rewrite itm_count_k_0 by lia.
    rewrite it_zero_count_spec. reflexivity. }
  clear Hcnt. zrebase.
  zbr Rfd false.                      (* [comment removed for export] *)
  zstep Rfd. zstep Rfd. zsetreg (2 * codes) ltac:(symmetry; apply zext32_x2; lia).   (* [comment removed for export] *)
  zstep Rfd.                          (* [comment removed for export] *)
  zstep Rfd.                          (* [comment removed for export] *)
  zstep Rfd.                          (* [comment removed for export] *)
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx ?Mx _) _ =>
    eapply (count_loop_s (Z.to_nat codes) 0 Rx [] Mx MD T) end.
  all: try first [lia | assumption | close_pregs | zreg].
  all: intros; rewrite cntA_eq in K; eapply K; eassumption.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition Kmax (bitsv : Z) (M : mem) (MD : Model) (T : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.TSet) : Prop :=
  forall R', PR R' [] -> zget_l R' [] kA7 = bitsv -> zget_l R' [] kT0 = mx -> zget_l R' [] kT2 = cA 15 ->
    2 <= mx -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x198)) (zupd R' []) M MD) T.
Definition Klow (bitsv : Z) (M : mem) (MD : Model) (T : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.TSet) : Prop :=
  forall R', PR R' [] -> zget_l R' [] kA7 = bitsv -> (forall j, 2 <= j <= 15 -> cA j = 0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x6b4)) (zupd R' []) M MD) T.

Lemma max_stage_2 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 2 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x188)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 2) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 2) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KL Rx) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 2) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 2); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 2); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_3 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 3 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x174)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 3) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 3) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_2 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 3) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 3); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 3); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_4 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 4 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x160)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 4) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 4) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_3 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 4) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 4); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 4); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_5 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 5 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x14c)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 5) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 5) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_4 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 5) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 5); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 5); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_6 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 6 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x138)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 6) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 6) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_5 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 6) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 6); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 6); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_7 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 7 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x124)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 7) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 7) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_6 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 7) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 7); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 7); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_8 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 8 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x110)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 8) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 8) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_7 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 8) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 8); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 8); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_9 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 9 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0xfc)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 9) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 9) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_8 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 9) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 9); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 9); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_10 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 10 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0xe8)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 10) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 10) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_9 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 10) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 10); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 10); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_11 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 11 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0xd4)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 11) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 11) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_10 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 11) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 11); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 11); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_12 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 12 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0xc0)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 12) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 12) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_11 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 12) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 12); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 12); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_13 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 13 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0xac)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 13) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 13) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_12 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 13) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 13); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 13); [lia | lia | exact Hz | exact NZ].
Qed.

Lemma max_stage_14 : forall Rb l M MD T bitsv,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bitsv ->
  (forall j, 14 < j <= 15 -> cA j = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kmax bitsv M MD T -> Klow bitsv M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x98)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  intros Rb l M MD T bitsv Hh HP LA7 Hz Hcnt KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 14) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 14) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_13 Rx [] M MD T bitsv) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. destruct (Z.eq_dec jj 14) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.
    zstep Rfd. zstep Rfd. zstep Rfd.                 (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 14); [lia | exact Hz | exact NZ].
    + zregv. symmetry. apply Hz. lia.
    + unfold mxA. rewrite (mx_found _ 14); [lia | lia | exact Hz | exact NZ].
Qed.

(* [comment removed for export] *)
Lemma max_entry_s : forall Rb l M MD T av,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = av ->
  mem_arr 2 R_segs M (sp + -136) 16 cA -> mem_u32 R_segs M pb bits ->
  Kmax bits M MD T -> Klow bits M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x80)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  intros Rb l M MD T av Hh HP LA7 Hcnt HB32 KF KL.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 15) as HRk.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  zstep Rfd. zsetreg bits ltac:(symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.ZTac.swrap32_small; lia).   (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 15) 0) as [Z0|NZ].
  - zbr Rfd true.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_14 Rx [] M MD T bits) end.
    all: try first [assumption | close_pregs | zreg].
    intros jj Hjj. replace jj with 15 by lia. exact Z0.
  - zbr Rfd false. zstep Rfd. zstep Rfd.   (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KF Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. symmetry. unfold mxA. apply (mx_found _ 15); [lia | intros; lia | exact NZ].
    + unfold mxA. rewrite (mx_found _ 15); [lia | lia | intros; lia | exact NZ].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
#[local] Abbreviation mn := (mnA lf lens_ofs codes).
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).

Definition Kleft (M : mem) (MD : Model) (T : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.TSet) : Prop :=
  forall R', PR R' [] -> zget_l R' [] kT0 = mx -> zget_l R' [] kT1 = mn -> zget_l R' [] kA7 = rt ->
    zget_l R' [] kT3 = (if mx =? 1 then 0 else 1) -> zget_l R' [] kT2 = cA 15 -> 1 <= mx ->
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x1d4)) (zupd R' []) M MD) T.
(* [comment removed for export] *)
Definition Kmax0 (M : mem) (MD : Model) (T : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.TSet) : Prop :=
  forall R', PR R' [] -> mx = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x6d8)) (zupd R' []) M MD) T.

Lemma mxmn_facts : 1 <= mx -> 1 <= mn <= mx /\ mx <= 15 /\ 1 <= rt <= 15 /\ mn <= rt /\
  rt = (let r := (if bits <? mx then bits else mx) in if mn <? r then r else mn).
Proof using C zc ret sp pb p wf cf nx ty.
  intros H1. pose proof C as C'. open_itc C'. pose proof (mx_range (cntA lf lens_ofs codes)) as MR.
  pose proof (mn_range (cntA lf lens_ofs codes) mx ltac:(unfold mxA in *; lia)) as NR.
  unfold rootA, itm_root. unfold mnA in *. unfold mxA in *.
  set (mxv := itm_max (cntA lf lens_ofs codes)) in *. set (mnv := itm_min (cntA lf lens_ofs codes) mxv) in *.
  destruct (Z.ltb_spec mxv bits); destruct (Z.ltb_spec bits mxv); try lia_std;
    destruct (Z.ltb_spec mxv mnv); destruct (Z.ltb_spec bits mnv); destruct (Z.ltb_spec mnv mxv); destruct (Z.ltb_spec mnv bits); cbv zeta; lia_std.
Qed.

(* [comment removed for export] *)
Lemma min_loop_s : forall fuel m Rb l M MD T r7,
  (Z.to_nat (mx - m) <= fuel)%nat -> 1 <= m < mx -> 2 <= mx <= 15 ->
  (forall jj, 1 <= jj < m -> cA jj = 0) ->
  m_halted MD = None -> PR Rb l ->
  zget_l Rb l kT1 = m -> zget_l Rb l kA6 = sp + -136 + 2 * m -> zget_l Rb l kT4 = mx - m ->
  zget_l Rb l kT0 = mx -> zget_l Rb l kA7 = r7 -> zget_l Rb l kT3 = 1 -> zget_l Rb l kT2 = cA 15 ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  (forall R', PR R' [] -> zget_l R' [] kT1 = mn -> zget_l R' [] kT0 = mx -> zget_l R' [] kA7 = r7 ->
     zget_l R' [] kT3 = 1 -> zget_l R' [] kT2 = cA 15 ->
     OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x1cc)) (zupd R' []) M MD) T) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x1b0)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf bits nx.
  induction fuel as [|fuel IH]; intros m Rb l M MD T r7 Hfuel Hm Hmx2 Hz Hh HP LT1 LA6 LT4 LT0 LA7 LT3 LT2 Hcnt K.
  { exfalso. lia. }
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range m) as HRm.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA m) 0) as [Z0|NZ].
  - zbr Rfd false.                    (* [comment removed for export] *)
    zstep Rfd. zsetreg (m + 1) ltac:(symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.ZTac.swrap32_small; lia).   (* [comment removed for export] *)
    zstep Rfd. zstep Rfd.             (* [comment removed for export] *)
    destruct (Z.eq_dec (m + 1) mx) as [Hlast|Hmore].
    + zbr Rfd false.                  (* [comment removed for export] *)
      zstep Rfd.                      (* [comment removed for export] *)
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
      all: try first [assumption | close_pregs | zreg].
      zregv. symmetry. unfold mnA. apply mn_all; [lia|].
      intros jj Hjj. destruct (Z.eq_dec jj m) as [->|]; [exact Z0 | apply Hz; lia].
    + zbr Rfd true.
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (IH (m + 1) Rx [] M MD T r7) end.
      all: try first [lia | assumption | close_pregs | zreg].
      intros jj Hjj. destruct (Z.eq_dec jj m) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K Rx) end.
    all: try first [assumption | close_pregs | zreg].
    zregv. symmetry. unfold mnA. apply mn_found; [lia | lia | exact Hz | exact NZ].
Qed.

(* [comment removed for export] *)
Lemma rootmin_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bits -> zget_l Rb l kT0 = mx -> zget_l Rb l kT2 = cA 15 ->
  2 <= mx ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kleft M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x198)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  intros Rb l M MD T Hh HP LA7 LT0 LT2 Hmx2 Hcnt KL.
  pose proof C as C'. open_itc C'.
  pose proof (mxmn_facts ltac:(lia)) as (MN1 & MX15 & RT & MNRT & RTEQ).
  (* [comment removed for export] *)
  assert (STEP : forall r7, r7 = (if bits <? mx then bits else mx) -> 1 <= r7 <= 15 ->
    forall Rx lx, m_halted MD = None -> PR Rx lx -> zget_l Rx lx kA7 = r7 -> zget_l Rx lx kT0 = mx -> zget_l Rx lx kT2 = cA 15 ->
    OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x1a0)) (zupd Rx lx) M MD) T).
  { intros r7 Hr7 Hr7b Rx lx Hh' HP' XA7 XT0 XT2. open_pregs HP'. zkeys. zrebase.
    zstep Rfd. zstep Rfd. zstep Rfd. zstep Rfd.     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx' _ _) _ => eapply (min_loop_s (Z.to_nat mx) 1 Rx' [] M MD T r7) end.
    all: try first [lia | assumption | close_pregs | zreg].
    intros R' HP2 YT1 YT0 YA7 YT3 YT2. open_pregs HP2. zkeys. zrebase.
    (* [comment removed for export] *)
    destruct (Z.ltb_spec mn r7).
    - zbr Rfd true.
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Ry _ _) _ => eapply (KL Ry) end.
      all: try first [assumption | close_pregs | zreg].
      + zregv. rewrite RTEQ. cbv zeta. subst r7. destruct (Z.ltb_spec mn (if bits <? mx then bits else mx)); lia.
      + zregv. destruct (Z.eqb_spec mx 1); lia.
    - zbr Rfd false. zstep Rfd.
      lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Ry _ _) _ => eapply (KL Ry) end.
      all: try first [assumption | close_pregs | zreg].
      + zregv. rewrite RTEQ. cbv zeta. subst r7. destruct (Z.ltb_spec mn (if bits <? mx then bits else mx)); lia.
      + zregv. destruct (Z.eqb_spec mx 1); lia. }
  open_pregs HP. zkeys. zrebase.
  destruct (Z.ltb_spec bits mx).
  - zbr Rfd true.
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (STEP bits _ _ Rx []) end.
    all: try first [assumption | close_pregs | zreg].
    all: destruct (Z.ltb_spec bits mx); lia.
  - zbr Rfd false. zstep Rfd.          (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (STEP mx _ _ Rx []) end.
    all: try first [assumption | close_pregs | zreg].
    all: destruct (Z.ltb_spec bits mx); lia.
  Unshelve. all: lia.
Qed.

(* [comment removed for export] *)
Lemma maxlow_s : forall Rb l M MD T,
  m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = bits ->
  (forall jj, 2 <= jj <= 15 -> cA jj = 0) ->
  mem_arr 2 R_segs M (sp + -136) 16 cA ->
  Kleft M MD T -> Kmax0 M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x6b4)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  intros Rb l M MD T Hh HP LA7 Hz Hcnt KL K0.
  pose proof C as C'. open_itc C'. open_pregs HP. zkeys.
  assert (HCr : forall j, 0 <= j < 16 -> 0 <= cA j < 65536) by (intros j _; pose proof (cA_range j); lia).
  pose proof (cA_range 1) as HR1. pose proof (Hz 15 ltac:(lia)) as Z15.
  zrebase.
  tstep Rfd.                          (* [comment removed for export] *)
  destruct (Z.eq_dec (cA 1) 0) as [Z0|NZ].
  - zbr Rfd true.                     (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (K0 Rx) end.
    all: try first [assumption | close_pregs | zreg].
    unfold mxA. apply mx_zero. intros jj Hjj. destruct (Z.eq_dec jj 1) as [->|]; [exact Z0 | apply Hz; lia].
  - zbr Rfd false.                    (* [comment removed for export] *)
    assert (MX1 : mx = 1) by (unfold mxA; apply (mx_found _ 1); [lia | intros jj Hjj; apply Hz; lia | exact NZ]).
    pose proof (mxmn_facts ltac:(lia)) as (MN1 & MX15 & RT & MNRT & RTEQ).
    zstep Rfd. zstep Rfd.             (* [comment removed for export] *)
    zstep Rfd. zbool.                 (* [comment removed for export] *)
    zstep Rfd. zstep Rfd.             (* [comment removed for export] *)
    zbr Rfd true.                     (* [comment removed for export] *)
    zstep Rfd.                        (* [comment removed for export] *)
    lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (KL Rx) end.
    all: try first [assumption | close_pregs | zreg].
    + zregv. rewrite RTEQ, MX1. cbv zeta. destruct (Z.ltb_spec bits 1); destruct (Z.ltb_spec mn 1); destruct (Z.ltb_spec mn bits); lia.
    + zregv. rewrite MX1. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma count_phase0_s : forall Rb l M MD T av,
  codes = 0 -> m_halted MD = None -> PR Rb l -> zget_l Rb l kA7 = av ->
  mem_arr 2 R_segs M (sp + -136) 16 (fun _ => 0) -> mem_u32 R_segs M pb bits ->
  Kmax0 M MD T ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes R_segs (zcfg R_segs (addr! (AddrP.f_inflate_table + 0x48)) (zupd Rb l) M MD) T.
Proof using C zc ret wf cf nx.
  intros Rb l M MD T av Hc0 Hh HP LA7 Hcnt HB32 K0.
  pose proof C as C'. open_itc C'.
  assert (ZALL : forall jj, cA jj = 0).
  { intros jj. rewrite cntA_eq, Hc0. unfold cntK. rewrite itm_count_k_0 by lia. apply it_zero_count_spec. }
  assert (MX0 : mx = 0) by (unfold mxA; apply mx_zero; intros; apply ZALL).
  assert (Hcnt' : mem_arr 2 R_segs M (sp + -136) 16 cA).
  { eapply mem_arr_ext; [exact Hcnt|]. intros jj Hjj. cbn beta. symmetry. apply ZALL. }
  open_pregs HP. zkeys. zrebase.
  zbr Rfd true.                       (* [comment removed for export] *)
  zstep Rfd. zsetreg bits ltac:(symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.ZTac.swrap32_small; lia).   (* [comment removed for export] *)
  lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK.TSet.realizes _ (zcfg _ _ ?Rx _ _) _ => eapply (max_stage_14 Rx [] M MD T bits) end.
  all: try first [assumption | close_pregs | zreg].
  - intros; apply ZALL.
  - intros R' _ _ _ _ Hmx. exfalso. lia.
  - intros R' HP' XA7 _. eapply maxlow_s; try eassumption.
    + intros; apply ZALL.
    + intros R'' _ _ _ _ _ _ Hmx. exfalso. lia.
Qed.
End S7IT.
End FXG.
